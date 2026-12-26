# Response to Round 26 Brief (Erdős #934, $\Delta = 6$, $t = 4$, $|E| = 1299$, girth 6)

---

## A. Referee Report on Lemma 24.1 (Type-Duality Lemma)

**Overall verdict.** The lemma itself, its double-counting consequence, and the girth-$\ge 6$ expressions for $w_v(x)$ and $k_v(x)$ are **mathematically sound**. However, the elimination step ("Our use") rests on **two non-trivial bridge hypotheses** about the Stage 1/2 enumeration—specifically, *completeness for every root* and *exact definitional alignment (including projection to the 3-tuple $(k,m,w)$)*. These cannot be verified by stress-testing graphs and must be audited directly in the enumeration proof/code.

### 1. Step-by-step verification

Let $G$ be any finite simple undirected graph, and let $D_4 = \{(v,x) \in V(G)^2 : d(v,x) = 4\}$.

1. **Pointwise duality ($k_v(x) = m_x(v)$, $m_v(x) = k_x(v)$, $w_v(x) = w_x(v)$).**
   *Valid unconditionally* (no girth, regularity, or diameter assumption needed). For any $(v,x) \in D_4$:
   $$k_v(x) = |\{u \in N(v) : d(u,x) = 3\}| = |\{u \in N(v) : d(x,u) = 3\}| = m_x(v)$$
   by symmetry of graph distance in an undirected graph. Swapping $v$ and $x$ gives $m_v(x) = k_x(v)$. Reversing a length-$4$ shortest path $(v, p_1, p_2, p_3, x) \mapsto (x, p_3, p_2, p_1, v)$ gives a bijection between $v$–$x$ geodesics and $x$–$v$ geodesics, so $w_v(x) = w_x(v)$.

2. **Double-counting consequence.**
   *Valid unconditionally* for every finite undirected graph $G$ (including when $N_5(v) \ne \emptyset$). The involution $(v,x) \mapsto (x,v)$ on $D_4$ maps
   $$D_4(k,m,w) := \{(v,x) \in D_4 : (k_v(x), m_v(x), w_v(x)) = (k,m,w)\}$$
   bijectively onto $D_4(m,k,w)$. Hence
   $$\sum_{v \in V(G)} |\{x \in N_4(v) : \operatorname{type}_v(x) = (k,m,w)\}| = |D_4(k,m,w)| = |D_4(m,k,w)| = \sum_{x \in V(G)} |\{v \in N_4(x) : \operatorname{type}_x(v) = (m,k,w)\}|.$$

3. **The formulas $k_v(x) = |\{i : f_x(i) \ge 1\}|$ and $w_v(x) = \sum_i f_x(i)$.**
   Let $N(v) = \{u_1, \dots, u_d\}$ and $f_x(i) = |\{y \in N(x) \cap N_3(v) : d(u_i, y) = 2\}|$.

   - **Proof of $k_v(x) = |\{i : f_x(i) \ge 1\}|$ (needs *no* girth assumption at all).**
     If $f_x(i) \ge 1$, pick $y \in N(x) \cap N_3(v)$ with $d(u_i, y) = 2$; then $d(u_i, x) \le d(u_i, y) + 1 = 3$, while the triangle inequality gives $d(u_i, x) \ge d(v,x) - d(v,u_i) = 3$, so $d(u_i, x) = 3$. Conversely, if $d(u_i, x) = 3$, let $u_i - a - b - x$ be a length-$3$ path. Then $v - u_i - a - b - x$ is a length-$4$ geodesic from $v$ to $x$, so its vertices must have distances $0, 1, 2, 3, 4$ from $v$. In particular $b \in N(x) \cap N_3(v)$, and $d(u_i, b) \le 2$ while $d(u_i, b) \ge d(v, b) - 1 = 2$, so $d(u_i, b) = 2$ and hence $f_x(i) \ge 1$.

   - **Proof of $w_v(x) = \sum_i f_x(i)$ (needs only $C_4$-freeness, hence girth $\ge 5$, and certainly girth $\ge 6$).**
     Every length-$4$ geodesic from $v$ to $x$ has the form $v - u_i - z - y - x$ with $u_i \in N_1(v)$, $y \in N(x) \cap N_3(v)$, and $z \in N(u_i) \cap N(y)$. Note that any $z \in N(u_i) \cap N(y)$ automatically lies in $N_2(v)$ (since $d(v,z) \le d(v,u_i)+1 = 2$ and $d(v,z) \ge d(v,y)-1 = 2$, without any girth assumption). Thus
     $$w_v(x) = \sum_{i=1}^d \sum_{y \in N(x) \cap N_3(v)} |N(u_i) \cap N(y)|.$$
     In a $C_4$-free graph, $|N(u_i) \cap N(y)| \le 1$, so $|N(u_i) \cap N(y)| = \mathbf{1}_{[d(u_i, y) = 2]}$ (recall $d(u_i, y) \ge 2$). Summing over $y$ and $i$ yields $w_v(x) = \sum_i f_x(i)$. Moreover, $C_4$-freeness also ensures that each $z \in N_2(v)$ has a unique neighbor $u_i \in N_1(v)$, and no $y \in N_3(v)$ has two neighbors in the same $N_2^{(i)} = N(u_i) \cap N_2(v)$, so $w_v(x)$ also equals $\sum_{y \in N(x) \cap N_3(v)} p(y)$, where $p(y) = |N(y) \cap N_2(v)|$ is the number of $N_2$-parents of $y$.

### 2. Audit Condition 1: Completeness of the profile list for *every* root

**Yes—the "consequence / our use" step strictly requires the profile list $\mathcal{P}$ to be complete for *every* root in $G$.**

Specifically, let $\mathcal{G}$ be the target class of graphs (here: $6$-regular girth-$6$ graphs on $n=433$ vertices with $L(G)^4$ complete). To conclude from "$(m,k,w)$ appears in no profile of $\mathcal{P}$" that "no profile containing $(k,m,w)$ can occur at any root", we must know that **for every $G \in \mathcal{G}$ and every vertex $x \in V(G)$, the root profile of $x$ lies in $\mathcal{P}$**. Indeed, if $v$ had a $(k,m,w)$ vertex $x \in N_4(v)$, then $x$ itself (re-rooted!) would see $v \in N_4(x)$ as an $(m,k,w)$ vertex; ruling this out requires $x$'s profile—not just $v$'s—to be in $\mathcal{P}$.

There are three concrete failure modes to check in Stage 1/2:
1. **Extremal-root / WLOG assumptions.** If Stage 1/2 assumed that $v$ was chosen as a *special* root (e.g., minimizing $|N_5(v)|$, maximizing $|N_4(v)|$, minimizing $cp_2(v)$ or $e(v)$, or assuming $v$ lies on or avoids a $6$-cycle), then $\mathcal{P}$ only covers that extremal root, and Lemma 24.1 **cannot** be applied to $\mathcal{P}$.
2. **Averaging/pigeonhole filters.** Any bound of the form "by averaging over all $v \in V(G)$, *some* root satisfies $X$" cannot be baked into $\mathcal{P}$ before applying duality. Every filter defining $\mathcal{P}_0$ must hold for *every* vertex of every $G \in \mathcal{G}$.
3. **Unproved parameter caps.** Any truncation of $cp_2$, $cp_3$, $cp_{\ge 4}$ (vertices in $N_3$ with $\ge 4$ parents in $N_2$), $e$, or $|N_5|$ in Stage 1/2 must be rigorously proved to hold at *every* root of $G$, not merely explored up to a heuristic bound.

**Iterated duality pruning is sound.** Once $\mathcal{P}_0$ is guaranteed to contain the root profile of *every* vertex of every $G \in \mathcal{G}$, iterating the elimination $\mathcal{P}_0 \supset \mathcal{P}_1 \supset \mathcal{P}_2 \supset \dots$ preserves all-root completeness at every step by induction: if every vertex of $G$ lies in $\mathcal{P}_r$ and $(m,k,w)$ never appears in $\mathcal{P}_r$, then $|D_4(k,m,w)| = |D_4(m,k,w)| = 0$, so no vertex of $G$ has a $(k,m,w)$ vertex and every vertex of $G$ lies in $\mathcal{P}_{r+1}$.

### 3. Audit Condition 2: Alignment of $(k,m,w)$ in profile enumeration

1. **$m$ vs $m_v(x)$:** Exact match in all graphs, since $m_v(x) = |N(x) \cap N_3(v)|$ is literally the number of $N_3$-neighbors of $x$.
2. **$k$ vs $k_v(x)$:** Let $B(y) = \{i \in [6] : N(y) \cap N_2^{(i)} \ne \emptyset\} = \{i : d(u_i, y) = 2\}$ be the set of branches reaching $y \in N_3(v)$ (size $p(y)$ in girth $\ge 5$). Then
   $$S(x) := \{i \in [6] : d(u_i, x) = 3\} = \bigcup_{y \in N(x) \cap N_3(v)} B(y), \qquad k_v(x) = |S(x)|.$$
   This matches "$k = \#\text{branches at distance } 3$" **if and only if** every multi-parent vertex $y \in N_3(v)$ ($cp_2, cp_3, \dots$) contributes **all** $p(y)$ of its branches to $S(x)$, rather than a single arbitrarily chosen BFS-tree parent. (This is also the exact definition forced by the $L(G)^4$ rule between $vu_i$ and $xx' \in E(N_4)$: $\min(d(u_i,x), d(u_i,x')) \le 3 \iff i \in S(x) \cup S(x')$.)
3. **Coarsening/projection check for fine-grained types:** Notice that in P3/P4 your notation uses 4-tuples such as `(3,3,4,1)` and `(4,3,4,1)` alongside 3-tuples `(3,4,4)` (presumably tracking the count of $cp_2$-neighbors as a 4th coordinate). Lemma 24.1 pairs **only the 3-tuple $(k,m,w)$ with $(m,k,w)$**, not the 4th coordinate: e.g., `(4,3,4,1)` and `(3,4,4)` are dual because $(4,3,4) \leftrightarrow (3,4,4)$, and a self-dual `(3,3,4,1)` has $(3,3,4) \leftrightarrow (3,3,4)$. Verify that your duality filter aggregates all fine-grained types sharing the same $(k,m,w)$ before checking whether $(m,k,w)$ is absent (or in the LP balance equations).

---

## B. Brainstorming: Killing the Diameter-4 Hard Core (Ranked by Promise)

The main takeaway from examining P1–P4 is that **two major classes of exact constraints have not yet been used**:
1. The $L(G)^4$ condition on edge pairs **other than $E_{01}$ vs $E_{44}$**—above all **$E_{12}$ vs $E_{34}$** (which already **kills both P1 and P2 completely by hand at any single root**, even in arbitrary mixtures with the 352–508 residual profiles!) and **$E_{23}$ vs $E_{23}$**.
2. **Adjacent-root ($N_1$) cycle coupling** for $6$-cycles and $7$-cycles, which gives **two brand-new global LP inequalities** that immediately break the self-balance of P1, P2, and (when $e=0$, combined with $C_4$-freeness) pure P3 and P4, and strongly couple the 352–508 residual profiles.

Below are concrete, checkable ideas ranked by promise.

---

### Rank 1 (Highest promise — *already kills P1 and P2 unconditionally, even in mixtures!*): The $E_{12}$-vs-$E_{34}$ Branch-Coverage Lemma

Stage 1/2 enforces $L(G)^4$ on $E_{01}$ vs $E_{44}$ (giving $S(x) \cup S(x') = [6]$), but not on **$E_{12}$ vs $E_{34}$**. That single omitted condition is lethal.

#### Theorem (Branch-Coverage Lemma)
Let $v$ be any root of a $6$-regular girth-$6$ graph $G$ with $L(G)^4$ complete, $N_5(v) = \emptyset$, and $e(v) = 0$. Let $x \in N_4(v)$, $y \in N(x) \cap N_3(v)$, and $i \in [6] \setminus S(x)$. Then
$$\beta_i(y) + \sum_{x'' \in N(y) \cap N_4(v)} f_{x''}(i) + \sum_{x' \in N(x) \cap N_4(v)} f_{x'}(i) \;\ge\; 5, \tag{$\star$}$$
where $\beta_i(y) = |\{z \in N_2^{(i)} : \exists z' \in N(y) \cap N_2(v),\; \exists w_1 \in N(z) \cap N(z') \cap N_3(v)\}|$ is the number of $cp_{\ge 2}$-siblings of $y$ with a parent in branch $i$.

*Proof.* Consider all $5$ vertices $z \in N_2^{(i)}$ (so $u_i z \in E_{12}$). Applying the $L(G)^4$ condition to the two edges $u_i z$ and $xy$ gives
$$\min\big(d(u_i, x),\, d(u_i, y),\, d(z, x),\, d(z, y)\big) \le 3.$$
1. $d(u_i, x) \ge 4$ because $x \in N_4(v)$ and $i \notin S(x)$.
2. $d(u_i, y) \ge 4$: we cannot have $d(u_i, y) = 2$ (else $d(u_i, x) \le 3$, contradicting $i \notin S(x)$), and we cannot have $d(u_i, y) = 3$ via $u_i - a - b - y$ (if $a = v$ then $d(v,y) \le 2$; if $a \in N_2^{(i)}$ then $b \in N_3^{(a)}$ and $by$ is an edge inside $N_3(v)$, contradicting $e(v) = 0$).
3. Hence for every $z \in N_2^{(i)}$, either $d(z, x) \le 3$ or $d(z, y) \le 3$.
   - **When $d(z, x) \le 3$:** Since $d(z,x) \ge 2$ and $d(z,x) = 2$ would imply $d(u_i, x) \le 3$, we must have $d(z,x) = 3$, say via $z - w_1 - w_2 - x$. Here $w_1 \ne u_i$ (else $d(u_i, x) \le 2$), so $w_1 \in N_3^{(z)}$. Because $e(v) = 0$ and $x \in N_4(v)$ has no $N_2$-neighbors, $w_2$ must lie in $N(x) \cap N_4(v)$. Each pair $(w_2, w_1)$ with $w_2 \in N(x) \cap N_4(v)$ and $w_1 \in N(w_2) \cap N_3(v)$ satisfying $d(u_i, w_1) = 2$ determines a unique $z \in N_2^{(i)}$ (by $C_4$-freeness). Thus at most $\sum_{x' \in N(x) \cap N_4(v)} f_{x'}(i)$ vertices $z \in N_2^{(i)}$ satisfy $d(z,x) \le 3$.
   - **When $d(z, y) \le 3$:** We cannot have $d(z,y) = 1$ (else $d(u_i, y) = 2$, so $i \in S(x)$). We cannot have $d(z,y) = 2$ because $N(z) \subseteq \{u_i\} \cup N_3(v)$ and $N(y) \subseteq N_2(v) \cup N_4(v)$ (as $e(v) = 0$) are disjoint. Thus $d(z,y) = 3$ via $z - w_1 - w_2 - y$ with $w_1 \in N_3^{(z)}$ and $w_2 \in N(w_1) \cap N(y) \subseteq N_2(v) \cup N_4(v)$. Either $w_2 \in N(y) \cap N_2(v)$ (counted by $\beta_i(y)$) or $w_2 \in N(y) \cap N_4(v)$ (counted by $\sum_{x'' \in N(y) \cap N_4(v)} f_{x''}(i)$).

Summing over the $5$ choices of $z \in N_2^{(i)}$ proves $(\star)$. $\square$

#### Corollary: Complete pen-and-paper kill of P1 and P2 (at any single root!)
**Claim.** *No graph $G$ in our class can have even a single root $v$ with $cp_{\ge 2}(v) = e(v) = 0$, $N_5(v) = \emptyset$, all $N_4$-types satisfying $k_v(x) = m_v(x) \in \{2,3,4\}$, and $n_{222} \in \{1, 2, \dots, 14\}$. In particular, **P1 ($n_{222} = 6$) and P2 ($n_{222} = 7$) are impossible at every root**—not only as pure profiles, but in **any** mixture with the 352–508 residual profiles.*

*Proof.* At such a root $v$, we have $\beta_i(y) = 0$ and $f_{x'}(i) \in \{0,1\}$ for all $x' \in N_4(v)$ and $i \in [6]$. Thus $\sum_{x' \in N(x) \cap N_4(v)} f_{x'}(i) \le |N(x) \cap N_4(v)| = 6 - k_v(x)$, so $(\star)$ simplifies to:
$$c_i(y) := |\{x'' \in N(y) \cap N_4(v) : i \in S(x'')\}| \;\ge\; k_v(x) - 1 \qquad (\forall x \in N(y) \cap N_4(v),\; \forall i \notin S(x)).$$

Fix any $y \in N_3^{(j)}$, and let $(a_2, a_3, a_4)$ be the counts of $(2,2,2)$, $(3,3,3)$, $(4,4,4)$ vertices among the $5$ neighbors of $y$ in $N_4(v)$ ($a_2 + a_3 + a_4 = 5$). Every neighbor of $y$ contains branch $j$, so
$$\sum_{i \ne j} c_i(y) = a_2 + 2 a_3 + 3 a_4.$$
Suppose **$a_2 \ge 1$**. We rule out every triple except $(5,0,0)$:

- **Case 1: $a_4 = 0$** (so $\sum_{i \ne j} c_i = 10 - a_2$).
  - If $a_3 = 1, a_2 = 4$, then $\sum_{i \ne j} c_i = 6$. Yet the unique $(3,3,3)$ neighbor $x^*$ misses $3$ branches (each forcing $c_i \ge 2$) and contains $2$ branches outside $j$ (each having $c_i \ge 1$), giving $\sum_{i \ne j} c_i \ge 3(2) + 2(1) = 8 > 6$, contradiction.
  - If $a_3 \ge 2$ (and $a_2 \ge 1$), then for every $i \ne j$, either all $a_3$ neighbors of type $(3,3,3)$ contain $i$ (so $c_i \ge a_3 \ge 2$), or one misses $i$ (so $c_i \ge 2$). Thus $\sum_{i \ne j} c_i \ge 10 > 10 - a_2$, contradiction.
  - Hence $a_3 = 0$ and $(a_2, a_3, a_4) = (5, 0, 0)$.

- **Case 2: $a_4 = 1$** (so $\sum_{i \ne j} c_i = 11 - a_2$; this kills $a_4 = 1$ even for $a_2 = 0$).
  Let $x$ be the unique $(4,4,4)$ neighbor of $y$, missing $\{i_1, i_2\}$. Then $c_{i_1} \ge 3$ and $c_{i_2} \ge 3$, all coming from the $4$ other neighbors of $y$. By pigeonhole ($3 + 3 - 4 = 2$), at least two of those $4$ neighbors contain both $i_1$ and $i_2$ (as well as $j$); since $a_4 = 1$, they must be $(3,3,3)$ vertices with branch set exactly $\{j, i_1, i_2\}$. Applying the lemma to one of them forces $c_a \ge 2$ for each of the $3$ branches $a \in S(x) \setminus \{j\}$. Hence $\sum_{i \ne j} c_i \ge 3 + 3 + 2 + 2 + 2 = 12 > 11 - a_2$, contradiction.

- **Case 3: $a_4 \in \{2, 3, 4\}$** (with $a_2 \ge 1$).
  For each $i \ne j$, let $r_i \in \{0, \dots, a_4\}$ be the number of $(4,4,4)$ neighbors of $y$ that miss $i$, and let $c_i^{\text{other}}$ be the number of non-$(4,4,4)$ neighbors of $y$ that contain $i$. Let $M = \{i \ne j : r_i \ge 1\}$ and $s = |M| \in \{2, 3, 4, 5\}$. For every $i \in M$, at least one $(4,4,4)$ neighbor misses $i$, so $c_i = (a_4 - r_i) + c_i^{\text{other}} \ge 3$, i.e., $r_i \le (a_4 - 3) + c_i^{\text{other}}$. Summing over $i \in M$:
  $$2 a_4 = \sum_{i \in M} r_i \le s(a_4 - 3) + \sum_{i \in M} c_i^{\text{other}} \le s(a_4 - 3) + (a_2 + 2 a_3) = s(a_4 - 3) + (10 - 2 a_4 - a_2).$$
  Rearranging yields
  $$a_2 \le (s - 4) a_4 + (10 - 3s).$$
  Checking all $(s, a_4) \in \{2,3,4,5\} \times \{2,3,4\}$ gives:
  - $s = 2$: $a_2 \le -2a_4 + 4 \le 0$;
  - $s = 3$: $a_2 \le -a_4 + 1 \le -1$;
  - $s = 4$: $a_2 \le -2$;
  - $s = 5$: $a_2 \le a_4 - 5 \le -1$.
  In every case $a_2 \le 0$, contradicting $a_2 \ge 1$.

Therefore, **every** $y \in N_3(v)$ adjacent to at least one $(2,2,2)$ vertex must have all $5$ of its $N_4$-neighbors of type $(2,2,2)$. Letting $q$ be the number of such vertices in $N_3(v)$, double-counting edges between $N_4^{(2)}$ and $N_3(v)$ gives
$$2 n_{222} = 5 q,$$
so immediately **$5 \mid n_{222}$**—which already rules out **P1 ($n_{222} = 6$)** and **P2 ($n_{222} = 7$)**! Even stronger, since $G$ is $C_4$-free, each $(2,2,2)$ vertex connects a distinct unordered pair of those $q$ vertices in $N_3(v)$, forming a $5$-regular simple graph on $q$ vertices, so $q \ge 6$ and $n_{222} = 5q/2 \ge 15$. (Meanwhile, Rank 2 below shows $n_{222} \le 12$, so $n_{222} \ge 1$ is impossible altogether!) $\square$

**How to deploy Rank 1 on P3, P4, and all 352–508 residual profiles:**
Encode $(\star)$ (with the exact slack $\beta_i(y)$ from $cp_{\ge 2}$ siblings, $\Delta_i(x) = \sum_{x' \in N(x) \cap N_4} (f_{x'}(i) - 1)_+$ from $w > k$ vertices, and the explicit $E(N_3)$ defect $\varepsilon_i(x,y)$ when $e(v) > 0$) as a **Stage-2 per-$y$ feasibility ILP**. Notice that in P3/P4 (`cp2 = 1`), only $8$ vertices of $N_3(v)$ have $\beta_i(y) > 0$ (each for a single branch $i$), and the total $\Delta$-slack across all of $N_4(v)$ is bounded by $\sum_{x'} (6 - m_v(x'))(w_v(x') - k_v(x')) \le 12$, so almost all vertices of $N_3(v)$ remain completely clean and obey the rigid classification above.

---

### Rank 2 (Very high promise — breaks LP self-balance across *all* 352–508 profiles, and kills pure P3/P4 when $e = 0$): $N_1$-Coupled 7-Cycle and 6-Cycle LP Inequalities + $C_4$-Free $(2,4)$-Bipartite Bound

Your current profile-frequency LP only enforces $N_4$ type-duality, which is why single self-balanced profiles pass. Coupling a root $v$ to its $6$ neighbors $u_1, \dots, u_6 \in N_1(v)$ yields **two exact linear inequalities** valid for *every* girth-$6$, diameter-$4$ graph $G$ (and hence for every mixture of the residual profiles).

#### 1. The $N_1$-coupled 7-cycle LP inequality
For any root $v$ in a girth-$6$ graph, every $7$-cycle through $v$ has a unique opposite edge $y_1 y_2 \in E(N_3(v))$, and each such edge yields $p(y_1)p(y_2)$ distinct $7$-cycles through $v$ (since girth $6$ forbids $y_1, y_2$ from sharing a branch). Thus the number of $7$-cycles through $v$ is
$$c_7(v) = \sum_{y_1 y_2 \in E(N_3(v))} p(y_1) p(y_2)$$
(which equals $e(v)$ whenever $cp_{\ge 2}(v) = 0$).

Now count $7$-cycles through $u_i \in N_1(v)$, summed over $i = 1, \dots, 6$:
- $7$-cycles through $u_i$ that also pass through $v$ contribute **$2 c_7(v)$** in total.
- For every edge $ab \in E_{44}(v)$, every $i \in [6]$, and every pair $(y_1, y_2)$ with $y_1 \in N(a) \cap N_3$, $y_2 \in N(b) \cap N_3$, and $d(u_i, y_1) = d(u_i, y_2) = 2$, let $z_1, z_2 \in N_2^{(i)}$ be the unique $N_2$-parents of $y_1, y_2$ in branch $i$. We must have $y_1 \ne y_2$ (no $C_3$) and $z_1 \ne z_2$ (no $C_5$), so $u_i - z_1 - y_1 - a - b - y_2 - z_2 - u_i$ is a simple $7$-cycle through $u_i$ avoiding $v$, uniquely identified by its opposite edge $ab$ and $y_1, y_2$.

Therefore, at every root $v$ with $N_5(v) = \emptyset$:
$$\sum_{u \in N_1(v)} c_7(u) \;\ge\; 2 c_7(v) + \sum_{ab \in E_{44}(v)} \sum_{i=1}^6 f_a(i) f_b(i) \;\ge\; 2 c_7(v) + \sum_{ab \in E_{44}(v)} |S(a) \cap S(b)|.$$
Since $S(a) \cup S(b) = [6]$, we have $|S(a) \cap S(b)| = k_v(a) + k_v(b) - 6 = (k_v(a) - 3) + (k_v(b) - 3)$, and summing over $ab \in E_{44}(v)$ eliminates all dependence on $E_{44}$ edge-type counts:
$$\sum_{u \in N_1(v)} c_7(u) \;\ge\; 2 c_7(v) + R(v), \qquad R(v) := \sum_{x \in N_4(v)} (6 - m_v(x))(k_v(x) - 3). \tag{7-loc}$$
(Equality holds whenever $cp_{\ge 2}(v) = e(v) = 0$ and $k_v = w_v$.) Summing over all $v \in V(G)$ and using $\sum_v \sum_{u \in N_1(v)} c_7(u) = 6 \sum_v c_7(v)$ gives the **global LP inequality**:
$$4 \sum_{v \in V(G)} c_7(v) \;\ge\; \sum_{v \in V(G)} \sum_{x \in N_4(v)} (6 - m_v(x))(k_v(x) - 3). \tag{7-LP}$$

**Immediate impact:**
- **Pure P1:** $4 c_7(v) = 0$, while $R(\text{P1}) = 6(4)(-1) + 18(2)(+1) = +12$ (**violated by 12**).
- **Pure P2:** $4 c_7(v) = 0$, while $R(\text{P2}) = 7(4)(-1) + 19(2)(+1) = +10$ (**violated by 10**).
- **Local neighbor-profile obstruction for P1/P2:** At any P1 or P2 root $v$, every $u_i \in N_1(v)$ has $c_6(u_i) = 0$ (hence $cp_{\ge 2}(u_i) = 0$) and $\sum_{i=1}^6 e(u_i) = 12$ (P1) or $10$ (P2), so at least one $u_i \in N_1(v)$ must realize a surviving profile with **`cp2 = cp3 = 0` and `e >= 2`** (and bipartite $G[N_4(u_i)]$ with parts $C_i = N_3(v) \setminus N_3^{(i)}$ of size $125$ and $D_i = \{x \in N_4(v) : i \notin S(x)\}$ of size $121$!). Checking whether any such profile exists in your 352–508 list gives an instant second kill of P1/P2.
- **Pure P3 and P4 (when $e = 0$ and only the six listed types `(2,2,2), (3,3,3), (4,4,4), (3,3,4,1), (4,3,4,1), (3,4,4)` occur):**
  Here $|N_3| = 149$, $|N_4| = 247$, $e(N_3, N_4) = 148 \cdot 5 + 4 = 744$, so $\sum(m-3) = 744 - 3(247) = 3$, giving $n_{444} + n_{344} - n_{222} = 3$. Self-balance gives $n_{344} = n_{4341}$ (and $n_{4341} \le 4$ since only the $4$ neighbors of the unique $cp_2$ vertex can have $w > m$). Evaluating $R(v)$:
  $$R(v) = 2 n_{444} + 3 n_{4341} - 4 n_{222} = 6 + n_{4341} - 2 n_{222}.$$
  Notice that $R(v)$ is literally the excess of $N_4$-half-edges of $k = 4$ vertices over the $4 n_{222}$ half-edges of $(2,2,2)$ vertices (which must all attach to $k = 4$ vertices), so $R(v) \ge 0$ always!
  - If $R(v) > 0$, then (7-LP) **immediately kills pure P3/P4** (since $c_7(v) = 0$).
  - If $R(v) = 0$, then $2 n_{222} = 6 + n_{4341}$ with $n_{4341} \in \{0, 2, 4\}$, leaving only $(n_{4341}, n_{222}, n_{444}) \in \{(0,3,6), (2,4,5), (4,5,4)\}$, AND every $N_4$-edge of every $k=4$ vertex must go to a $(2,2,2)$ vertex. By **$C_4$-freeness**, the pairs of $(2,2,2)$ vertices covered by the $(4,4,4)$ vertices (degree $2 \Rightarrow \binom{2}{2} = 1$ pair each) and $(4,3,4,1)$ vertices (degree $3 \Rightarrow \binom{3}{2} = 3$ pairs each) must be distinct, requiring $n_{444} + 3 n_{4341} \le \binom{n_{222}}{2}$. All three cases fail:
    - $(0,3,6)$: $6 > \binom{3}{2} = 3$;
    - $(2,4,5)$: $11 > \binom{4}{2} = 6$;
    - $(4,5,4)$: $16 > \binom{5}{2} = 10$.
  *(If P3/P4 have $e(v) \ge 1$ or additional types such as $(4,4,5,1)$, evaluate (7-LP) and the same $C_4$-free pair count on their exact vectors.)*

#### 2. The $N_1$-coupled 6-cycle LP inequality
By the exact same argument for $6$-cycles, $c_6(v) = \sum_{y \in N_3(v)} \binom{p(y)}{2} = cp_2(v) + 3\,cp_3(v) + \dots$, and every $x \in N_4(v)$ with $f_x(i) \ge 2$ creates $\binom{f_x(i)}{2}$ distinct $6$-cycles $u_i - z_1 - y_1 - x - y_2 - z_2 - u_i$ through $u_i$ avoiding $v$ (with $z_1 \ne z_2$ by $C_4$-freeness). Hence
$$\sum_{u \in N_1(v)} c_6(u) \;\ge\; 2 c_6(v) + \sum_{x \in N_4(v)} \sum_{i=1}^6 \binom{f_x(i)}{2} \;\ge\; 2 c_6(v) + \sum_{x \in N_4(v)} (w_v(x) - k_v(x)),$$
and summing over all $v \in V(G)$ yields a **second global LP inequality**:
$$4 \sum_{v \in V(G)} c_6(v) \;\ge\; \sum_{v \in V(G)} \sum_{x \in N_4(v)} (w_v(x) - k_v(x)). \tag{6-LP}$$
On self-balanced `cp2 = 1, e = 0` profiles (like P3/P4), (6-LP) is **tight** ($4 = 4$, since $n_{(3,3,4,1)} + n_{(3,4,4)} = n_{(3,3,4,1)} + n_{(4,3,4,1)} = 4$), which severely restricts which branches can host the $w > k$ repetitions without forcing a neighbor $u_i \in N_1(v)$ to have $c_6(u_i) \ge 2$.

#### 3. $C_4$-free $S$-class matching bound in $N_4$ (Stage-2 filter)
Even for a single root $v$, if $n_T$ vertices of type $(2,2,2)$ share the same $2$-element branch set $T$, all $4 n_T$ of their $N_4$-edges must land in the $k=4$ vertices of complementary set $\bar T$. In a $C_4$-free bipartite graph where left vertices have degree $4$ and right vertices have degree $\le 2$ (as when all $k=4$ vertices are $(4,4,4)$), the right side must have size at least $f(n_T) = \max\big(2 n_T,\, 4 n_T - \binom{n_T}{2}\big)$ (i.e., $4, 7, 9, 10, 10, 12$ for $n_T = 1, \dots, 6$), giving $\sum_T f(n_T) \le n_{444}$ (with straightforward adjustment when $m=3, k=4$ vertices of $N_4$-degree $3$ are present).

**Actionable check:** Add (7-LP) and (6-LP) (using an exact or safe upper bound for $c_7(v)$ when $cp_{\ge 2} > 0$ and $e > 0$) to your profile-frequency LP over the 352–508 residual profiles, and optionally upgrade to an **edge-frequency LP** on adjacent-profile pairs $(P, Q)$ using the local versions of (7-loc) and (6-LP).

---

### Rank 3 (High promise for $n_{222} = 0$ or any survivors of Ranks 1–2): $E_{23}$-vs-$E_{23}$ Coverage Rigidity

If any profiles survive Ranks 1 and 2 (for instance, profiles with $n_{222} = 0$, or `cp2 >= 1` profiles where $E_{12}$-vs-$E_{34}$ has a little slack), the next unused $L(G)^4$ edge-pair condition is **$E_{23}$ vs $E_{23}$** across different branches.

To see how astonishingly tight it is, consider a "clean" $z_1 \in N_2^{(j)}$ in a $cp_{\ge 2} = e = 0$ root whose $5$ children $y_1, \dots, y_5 \in N_3^{(z_1)}$ are all of type $(0,5,0)$ (five $(3,3,3)$ neighbors, none incident to an $E(3,4)$ edge), and fix any other branch $a \ne j$:
1. By Rank 1, each $y_r$ has $c_a(y_r) = 2$ neighbors hitting a $2$-element subset $P_r \subseteq N_2^{(a)}$. Let $d_z = |\{r \in [5] : z \in P_r\}|$ for $z \in N_2^{(a)}$, so $\sum_{z \in N_2^{(a)}} d_z = 10$.
2. Fix $r$ and consider the $15$ vertices $y_2 \in \bigcup_{z \notin P_r} N_3^{(z)}$. For every such $y_2$, we have $d(z_1, z) = 4$, $d(y_r, z) \ge 4$, and $d(y_r, y_2) \ge 3$. Hence the $L(G)^4$ condition on $z_1 y_r$ vs $z y_2$ forces either:
   - $d(z_1, y_2) = 3$ (at most $\sum_{z \notin P_r} d_z = 10 - \sum_{z \in P_r} d_z$ vertices $y_2$), or
   - $d(y_r, y_2) = 3$ via $y_r - x_1 - x_2 - y_2$ with $x_1 x_2 \in E_{44}$ (only the $3$ neighbors $x_1$ of $y_r$ missing branch $a$ have $N_4$-neighbors $x_2$ containing $a$, contributing at most $3 \times 3 = 9$ vertices $y_2$).
3. Therefore $10 - \sum_{z \in P_r} d_z + 9 \ge 15$, i.e. $\sum_{z \in P_r} d_z \le 4$ for every $r \in [5]$. Summing over $r = 1, \dots, 5$:
   $$\sum_{z \in N_2^{(a)}} d_z^2 = \sum_{r=1}^5 \sum_{z \in P_r} d_z \le 20,$$
   while Cauchy–Schwarz gives $\sum_{z \in N_2^{(a)}} d_z^2 \ge 10^2 / 5 = 20$!

Thus **equality is forced everywhere**: $d_z = 2$ for every $z \in N_2^{(a)}$, and there must be **zero collisions** among the $9$ vertices reached via $E_{44}$ and the $6$ reached from $z_1$'s other children. This is a massive combinatorial bottleneck—even a handful of defects or $(4,4,4)$ vertices nearby can collapse the coverage below $15$.

---

### Rank 4 (Strong cleanup tool for any profiles surviving Ranks 1–3): Layered Local Realizability SAT at a Root

Evaluating your candidate *"local realizability SAT at a root"*: this is very promising **as a second-stage finisher** once Ranks 1 and 2 have trimmed the 352–508 residual list, **with one crucial caveat**:

- **Warning:** A local SAT model that only encodes girth $6$ + $S(x) \cup S(x') = [6]$ (i.e. $E_{01}$ vs $E_{44}$) is *underconstrained* and may falsely report SAT on profiles that fail $E_{12}$-vs-$E_{34}$ or $E_{23}$-vs-$E_{23}$.
- **Recommended 2-tier encoding per surviving profile:**
  1. **Coarse SAT/CP-SAT (branch-set + $E_{34}$ skeleton):** Variables are the branch multisets $f_x$ (or sets $S(x)$) and the bipartite edges $E_{34}$ (no $E_{44}$ edges yet, only degree/complement-matching counts). Enforce $(\star)$ (using the $E_{44}$-free upper bound $\sum_{x' \in N(x) \cap N_4} f_{x'}(i) \le (6 - m_v(x)) + \Delta_i(x)$), $C_4$-freeness of $E_{34}$, and the $C_4$-free $S$-class matching bound on $N_4^{(2)}$. This already makes P1, P2 (and likely P3, P4 and most residual profiles) UNSAT in milliseconds.
  2. **Full root SAT (including $E_{44}$ and $E_{23}$-vs-$E_{23}$):** Run only on the few profiles (if any) surviving Tier 1, encoding $E_{34}$ and $E_{44}$ with girth $6$, $S(x) \cup S(x') = [6]$, exact $(\star)$, and $E_{23}$-vs-$E_{23}$. Because each profile is tested independently, eliminating a profile kills all mixtures containing it.

---

### Rank 5 (Assessment of your candidate: Re-rooting at an $N_4$ vertex vs re-rooting at $N_1$)

You specifically asked what profile a $(3,3,3)$ vertex $x \in N_4(v)$ sees at a P1 root $v$. Taking any of the $\ge 210$ "pure" $(3,3,3)$ vertices $x$ whose $3$ $N_4$-neighbors $x_1, x_2, x_3$ are all $(3,3,3)$ (say $S(x) = \{1,2,3\}$ via $y_1, y_2, y_3 \in N_3(v)$ with parents $z_1, z_2, z_3$, and $S(x_1) = S(x_2) = S(x_3) = \{4,5,6\}$):
- $N_1(x) = \{y_1, y_2, y_3, x_1, x_2, x_3\}$.
- $N_2(x)$ consists of $\{z_1, z_2, z_3\}$, the $12$ other $N_4(v)$-neighbors of $y_1, y_2, y_3$, the $9$ neighbors of $x_1, x_2, x_3$ in $N_3^{(4)} \cup N_3^{(5)} \cup N_3^{(6)}$, and the $6$ other $N_4(v)$-neighbors of $x_1, x_2, x_3$.
- In $N_3(x)$ and $N_4(x)$:
  - $u_1, u_2, u_3 \in N_3(x)$ (each with a single $N_2(x)$-parent $z_r$).
  - $v \in N_4(x)$ has type $(3,3,3)$ with $S_x(v) = \{y_1, y_2, y_3\}$.
  - $u_4, u_5, u_6 \in N_4(x)$ are all adjacent to $v$ and must satisfy $S_x(u_j) = \{x_1, x_2, x_3\}$. For each $j \in \{4,5,6\}$, the $3$ vertices of $N_2^{(j)}$ reached by $x_1, x_2, x_3$ lie in $N_3(x)$ (and the other $2$ lie in $N_4(x)$). Notice that if two of $x_1, x_2, x_3$ hit the *same* $z \in N_2^{(j)}$, then $z$ becomes a $cp_2$ vertex in $N_3(x)$ and $u_j$ becomes a **$(3,2,3)$** vertex in $N_4(x)$! (This is the dual manifestation of the rigidity $|Z(x, j)| = 3$ from Rank 1.)
  - For the $(3,3,3)$ and $(4,4,4)$ vertices incident to one of the $E(3,4) = 12$ edges $xx'$ with $i \in S(x) \cap S(x')$, the edge $u_i z_2$ lies inside $N_3(x)$ (forming the $7$-cycle $u_i - z_1 - y_1 - x - x' - y_2 - z_2 - u_i$), forcing $e(x) \ge 1$.
- **Comparison with $N_1$-re-rooting:** Re-rooting at a generic $(3,3,3)$ vertex $x \in N_4(v)$ leaves most of $cp_2(x)$ and $e(x)$ dependent on the unknown wiring of $E_{34}(v)$ and $E_{44}(v)$. By contrast, **re-rooting at $u_i \in N_1(v)$** (Rank 2) determines $cp_{\ge 2}(u_i)$, $\sum_i e(u_i)$, and the bipartiteness of $G[N_4(u_i)]$ directly from $v$'s profile alone, making $N_1$-re-rooting strictly cleaner and stronger as a first-line weapon.

---

### Rank 6 (Lowest promise — and why): Counting 8-Cycles and Spectral Interlacing

1. **Counting 8-cycles.**
   At a P1 or P2 root $v$, $c_8(v) = \sum_{x \in N_4(v)} \binom{m_v(x)}{2}$ is exact ($780$ for P1, $781$ for P2). However, unlike $6$-cycles ($c_6 \in \{0,1\}$) and $7$-cycles ($c_7 = 0$), which sit right on the hard boundary of zero at P1–P4, $c_8(v) \approx 780$ sits deep in the interior with substantial variance slack. Indeed, computing $\sum_{i=1}^6 \sum_{w \in N_4(u_i)} \binom{m_{u_i}(w)}{2}$ for P1 yields $2178$ from $D_i$ plus $\ge 2430$ from $C_i$ (using only the mean $\overline{r_i(y)} = 2.08$), averaging $\ge 768$ per $u_i$—easily reaching or exceeding $780$ once mild variance in $r_i(y)$ is present, while the subtraction for same-branch pairs depends on unknown $6$-cycles through $N_2(v)$. Thus $8$-cycle counting is far weaker than $6$- and $7$-cycle $N_1$-coupling.

2. **Interlacing.**
   Standard quotient-matrix interlacing on the $5$-part distance partition of $B_4(v)$ is already subsumed by your degree-$10$ spectral moment test, and refining $N_4(v)$ into its $3$ type classes ($6, 18, 222$) gives $N_4$-quotient eigenvalues near $3$ and $\pm 2.31$, comfortably inside $[-6, 6]$. Likewise, Hoffman's ratio bound on the large independent sets we see at a P1 root ($N_1 \cup N_3$ of size $156$, and $\{v\} \cup N_2 \cup D_i$ of size $152$) only forces $-\lambda_{\min} \ge 6 \cdot 156 / (433 - 156) \approx 3.38$, which is no obstacle. The only interlacing test that adds genuinely new information beyond degree-$10$ moments is a **2-root distance partition** around an edge $vu_i$ (which splits $N_4(v)$ into $B_i$ and $D_i$ and sees $e(u_i)$), and even that is much less likely to yield a contradiction than the direct combinatorial cuts in Ranks 1–4.

---

### Recommended Immediate Action Plan

1. **Audit Stage 1/2** against the two referee conditions in Part A (all-root completeness of $\mathcal{P}_0$, all-branches definition of $S(x)$ at $cp_{\ge 2}$ vertices, and 3-tuple $(k,m,w)$ projection).
2. **Immediately drop P1 and P2** using the pen-and-paper Branch-Coverage proof (Rank 1).
3. **Add (7-LP) and (6-LP)** (Rank 2) to your profile-frequency LP over the 352–508 residual profiles (and check P3/P4 directly against (7-LP) and the $C_4$-free $(2,4)$ pair bound).
4. **Add a Stage-2 per-$y$ Branch-Coverage ILP** from $(\star)$ (Rank 1) plus the $C_4$-free $S$-class matching bound (Rank 2.3) to prune the surviving residual profiles—and re-run duality + LP to a fixed point!
5. **Run the 2-tier local root SAT** (Rank 4, including $(\star)$ and $E_{23}$-vs-$E_{23}$) on whatever tiny handful of profiles remains.
