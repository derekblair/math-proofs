# Round 29 Response: Three Complete Theorems for Families A and B

Throughout, $G$ is a $6$-regular graph of girth $6$ on $n = 433$ vertices with $L(G)^4$ complete and $N_5(v) = \emptyset$ at every root $v$. For a root $v$, recall:
- $N_1(v) = \{u_1, \dots, u_6\}$, $N_2^{(i)} = N(u_i) \cap N_2(v)$ (size $5$), and $N_3^{(i)} = \{y \in N_3(v) : d(u_i, y) = 2\}$.
- For $y \in N_3(v)$, $p(y) = |N(y) \cap N_2(v)|$ and $B(y) = \{i \in [6] : d(u_i, y) = 2\}$ (with $|B(y)| = p(y)$ by $C_4$-freeness).
- For $x \in N_4(v)$, $f_x(i) = |\{y \in N(x) \cap N_3(v) : d(u_i, y) = 2\}|$, $S(x) = \{i \in [6] : f_x(i) \ge 1\}$, $k_v(x) = |S(x)|$, $m_v(x) = |N(x) \cap N_3(v)|$, and $w_v(x) = \sum_{i=1}^6 f_x(i)$.
- Define the per-branch and total geodesic-repetition excesses:
  $$\delta_x(i) := \max(0,\, f_x(i) - 1), \qquad \Delta(x) := \sum_{i=1}^6 \delta_x(i) = w_v(x) - k_v(x).$$
- For $y \in N_3(v)$ and $i \in [6]$, define
  $$F_i(y) := \sum_{x'' \in N(y) \cap N_4(v)} f_{x''}(i),$$
  and for $x \in N_4(v)$ and $i \notin S(x)$, define
  $$D_i(x) := \sum_{x' \in N(x) \cap N_4(v)} \delta_{x'}(i).$$

**Rewrite of Lemma $(\star)$ (Branch-Coverage).** Let $v$ be a root with $e(v) = 0$. For any $x \in N_4(v)$, $y \in N(x) \cap N_3(v)$, and $i \in [6] \setminus S(x)$, every $x' \in N(x) \cap N_4(v)$ satisfies $S(x) \cup S(x') = [6]$, hence $i \in S(x')$, so $f_{x'}(i) = 1 + \delta_{x'}(i)$. Since $|N(x) \cap N_4(v)| = 6 - m_v(x)$, we have
$$\sum_{x' \in N(x) \cap N_4(v)} f_{x'}(i) = (6 - m_v(x)) + D_i(x).$$
Substituting this into $(\star)$ gives the exact equivalent form used throughout Theorems 1 and 2:
$$\beta_i(y) + F_i(y) + D_i(x) \;\ge\; m_v(x) - 1 \qquad (\forall x \in N_4(v),\; \forall y \in N(x) \cap N_3(v),\; \forall i \in [6] \setminus S(x)). \tag{$\star'$}$$

---

## Theorem 1 (Elimination of `(2,4,4)` vertices in Families A and B at a single root)

**Hypotheses.** Let $v$ be a root with $e(v) = 0$, no $p \ge 3$ vertices in $N_3(v)$ (so every $y \in N_3(v)$ has $p(y) \in \{1, 2\}$), and $w_v(x) \le 4$ for every $x \in N_4(v)$. Suppose $N_4(v)$ contains a vertex $x_0$ of type `(2,4,4)` (i.e., $k_v(x_0) = 2$ and $m_v(x_0) = w_v(x_0) = 4$). Let $n_{w=4} := |\{x \in N_4(v) : w_v(x) = 4\}|$.

**Conclusions.**
1. $n_{w=4} \ge 17 - cp_2(v)$.
2. If in addition $cp_2(v) = 0$, then
   $$\sum_{x' \in N_4(v)} (6 - m_v(x'))\Delta(x') \;\ge\; \begin{cases} 20 & \text{if } \{f_{x_0}(i) : i \in S(x_0)\} = \{2, 2\}, \\ 28 & \text{if } \{f_{x_0}(i) : i \in S(x_0)\} = \{3, 1\}. \end{cases}$$

### Proof

Without loss of generality, let $S(x_0) = \{1, 2\}$, so $f_{x_0}(1) + f_{x_0}(2) = 4$ and $f_{x_0}(i) = 0$ for $i \in \{3, 4, 5, 6\}$.

**Step 1: $D_i(x_0) = 0$ for all $i \in \{3, 4, 5, 6\}$.**
Let $x' \in N(x_0) \cap N_4(v)$. By the clique rule $S(x_0) \cup S(x') = [6]$, we have $\{3, 4, 5, 6\} \subseteq S(x')$, so $k_v(x') \ge 4$. By hypothesis $w_v(x') \le 4$, and always $k_v(x') \le w_v(x')$. Hence $k_v(x') = w_v(x') = 4$, which implies $\Delta(x') = 0$, so $\delta_{x'}(i) = 0$ for all $i \in [6]$. Summing over $x' \in N(x_0) \cap N_4(v)$ yields $D_i(x_0) = 0$ for all $i \in \{3, 4, 5, 6\}$.

**Step 2: Structure of the four $N_3$-neighbors of $x_0$.**
Let $N(x_0) \cap N_3(v) = \{y_1, y_2, y_3, y_4\}$. Since $w_v(x_0) = \sum_{r=1}^4 p(y_r) = 4$ and each $p(y_r) \ge 1$, every $y_r$ has $p(y_r) = 1$; let $z_r \in N_2^{(1)} \cup N_2^{(2)}$ be the unique $N_2$-parent of $y_r$, and let $j_r \in \{1, 2\}$ be the branch of $y_r$ (with $j_r' \in \{1, 2\} \setminus \{j_r\}$ the other branch of $S(x_0)$).

The four parents $z_1, z_2, z_3, z_4$ are pairwise distinct: if $z_r = z_s$ for $r \ne s$, then $z_r - y_r - x_0 - y_s - z_r$ would be a $4$-cycle, contradicting girth $6$.

For each $r \in \{1, 2, 3, 4\}$, let $B_r := \sum_{i \in \{3,4,5,6\}} \beta_i(y_r)$, where $\beta_i(y_r)$ counts $z \in N_2^{(i)}$ sharing a common $N_3$-child (necessarily a $p=2$ vertex) with $z_r$. By $C_4$-freeness, a $p=2$ vertex $y^* \in N_3(v)$ has two parents $z^*, z^{**}$ in distinct branches; it contributes to $\sum_{r=1}^4 B_r$ only if one parent belongs to $\{z_1, z_2, z_3, z_4\} \subseteq N_2^{(1)} \cup N_2^{(2)}$ and the other belongs to $\bigcup_{i=3}^6 N_2^{(i)}$. Because $z_1, z_2, z_3, z_4$ are distinct, each $p=2$ vertex contributes at most $1$ to $\sum_{r=1}^4 B_r$. Therefore:
$$B := \sum_{r=1}^4 B_r \;\le\; cp_2(v).$$

**Step 3: Lower and upper bounds on $\sum_{i \ne j_r} F_i(y_r)$.**
Fix $r \in \{1, 2, 3, 4\}$. Since $p(y_r) = 1$ and $e(v) = 0$, we have $|N(y_r) \cap N_4(v)| = 5$; write $A_r := (N(y_r) \cap N_4(v)) \setminus \{x_0\}$, so $|A_r| = 4$.

- *Lower bound:* Applying $(\star')$ to $(x_0, y_r, i)$ for each $i \in \{3, 4, 5, 6\}$, using $m_v(x_0) = 4$ and $D_i(x_0) = 0$, gives
  $$F_i(y_r) \;\ge\; 3 - \beta_i(y_r) \qquad (i \in \{3, 4, 5, 6\}).$$
  Also, since $x_0 \in N(y_r) \cap N_4(v)$, we have $F_{j_r'}(y_r) \ge f_{x_0}(j_r')$. Summing over all $i \in [6] \setminus \{j_r\}$ gives
  $$\sum_{i \ne j_r} F_i(y_r) \;\ge\; f_{x_0}(j_r') + 12 - B_r. \tag{1}$$

- *Upper bound:* Since $x_0$ contributes $w_v(x_0) - f_{x_0}(j_r) = f_{x_0}(j_r')$ to $\sum_{i \ne j_r} F_i(y_r)$, and each $x \in A_r$ satisfies $f_x(j_r) \ge 1$ and $w_v(x) \le 4$ (so $w_v(x) - f_x(j_r) \le 3$, and $\le 2$ whenever $w_v(x) \le 3$), writing $a_{w=4}(r) := |\{x \in A_r : w_v(x) = 4\}|$ gives
  $$\sum_{i \ne j_r} F_i(y_r) = f_{x_0}(j_r') + \sum_{x \in A_r} \big(w_v(x) - f_x(j_r)\big) \;\le\; f_{x_0}(j_r') + 3 a_{w=4}(r) + 2\big(4 - a_{w=4}(r)\big) = f_{x_0}(j_r') + 8 + a_{w=4}(r). \tag{2}$$

Comparing (1) and (2) yields
$$a_{w=4}(r) \;\ge\; 4 - B_r \qquad (r = 1, 2, 3, 4). \tag{3}$$

**Step 4: Proof of Conclusion 1.**
The sets $A_1, A_2, A_3, A_4$ are pairwise disjoint (if $x \in A_r \cap A_s$ for $r \ne s$, then $x_0 - y_r - x - y_s - x_0$ is a $4$-cycle), and none contains $x_0$. Since $w_v(x_0) = 4$, summing (3) over $r = 1, 2, 3, 4$ gives
$$n_{w=4} \;\ge\; 1 + \sum_{r=1}^4 a_{w=4}(r) \;\ge\; 1 + 16 - B \;\ge\; 17 - cp_2(v).$$

**Step 5: Proof of Conclusion 2 (when $cp_2(v) = 0$).**
Now assume $cp_2(v) = 0$, so $w_v(x) = m_v(x)$ for all $x \in N_4(v)$ and $B_r = 0$ for all $r$. Then (1) and (2) give
$$f_{x_0}(j_r') + 12 \;\le\; \sum_{i \ne j_r} F_i(y_r) \;\le\; f_{x_0}(j_r') + 8 + a_{w=4}(r) \;\le\; f_{x_0}(j_r') + 12,$$
so equality holds everywhere for every $r \in \{1, 2, 3, 4\}$:
- Every $x \in A_r$ has $m_v(x) = 4$ and $f_x(j_r) = 1$;
- $F_{j_r'}(y_r) = f_{x_0}(j_r')$, which means $f_x(j_r') = 0$ (i.e., $j_r' \notin S(x)$) for every $x \in A_r$.

Applying $(\star')$ to $(x, y_r, j_r')$ for each $x \in A_r$ (with $\beta_{j_r'}(y_r) = 0$ and $m_v(x) = 4$) gives
$$f_{x_0}(j_r') + D_{j_r'}(x) \;\ge\; 3 \implies D_{j_r'}(x) \;\ge\; 3 - f_{x_0}(j_r') \qquad (\forall x \in A_r).$$
Let $A := A_1 \sqcup A_2 \sqcup A_3 \sqcup A_4$ (size $16$).
- If $f_{x_0}(1) = f_{x_0}(2) = 2$, then two $y_r$'s lie in branch $1$ ($8$ vertices $x \in A$ with $D_2(x) \ge 1$) and two lie in branch $2$ ($8$ vertices $x \in A$ with $D_1(x) \ge 1$), so $\sum_{x \in A} (D_1(x) + D_2(x)) \ge 16$.
- If $\{f_{x_0}(1), f_{x_0}(2)\} = \{3, 1\}$, WLOG $f_{x_0}(1) = 3$ and $f_{x_0}(2) = 1$; then three $y_r$'s lie in branch $1$ ($12$ vertices $x \in A$ with $D_2(x) \ge 3 - 1 = 2$), so $\sum_{x \in A} (D_1(x) + D_2(x)) \ge 24$.

Finally, no vertex $x \in A$ is adjacent to $x_0$ (if $x \in A_r$ were adjacent to $x_0$, then $x_0 - y_r - x - x_0$ would be a $3$-cycle). Hence in the sum
$$\sum_{x \in A} \big(D_1(x) + D_2(x)\big) = \sum_{x \in A} \sum_{x' \in N(x) \cap N_4(v)} \big(\delta_{x'}(1) + \delta_{x'}(2)\big),$$
$x_0$ never appears as $x'$, and each $x' \in N_4(v) \setminus \{x_0\}$ appears at most $|N(x') \cap N_4(v)| = 6 - m_v(x')$ times. Since $\delta_{x'}(1) + \delta_{x'}(2) \le \Delta(x')$, we obtain
$$\sum_{x' \in N_4(v) \setminus \{x_0\}} (6 - m_v(x'))\Delta(x') \;\ge\; \sum_{x \in A} \big(D_1(x) + D_2(x)\big) \;\ge\; \begin{cases} 16 & \text{if } \{f_{x_0}(1), f_{x_0}(2)\} = \{2, 2\}, \\ 24 & \text{if } \{f_{x_0}(1), f_{x_0}(2)\} = \{3, 1\}. \end{cases}$$
Adding $(6 - m_v(x_0))\Delta(x_0) = 2 \cdot 2 = 4$ gives Conclusion 2. $\square$

### Immediate kills from Theorem 1 (all at a single root, hence killed in all mixtures)
- Family A, `n222=4: (2,4,4)×1, (3,4,4)×4, (4,4,4)×11`: fails both $n_{w=4} = 16 < 17$ and $\sum(6-m)\Delta = 12 < 20$.
- Family A, `n222=6: (2,4,4)×1, (4,4,4)×17`: fails $\sum(6-m)\Delta = 4 < 20$.
- Family A, `n222=4: (2,4,4)×4, (4,4,4)×12`: fails both $n_{w=4} = 16 < 17$ and $\sum(6-m)\Delta = 16 < 20$.
- Family B, `cp2=1, n222=2: (2,4,4)×2, (3,2,3,1)×4, (4,4,4)×7`: fails $n_{w=4} = 9 < 17 - 1 = 16$.

---

## Theorem 2 (Elimination of $n_{344} \in \{1, 2, 3, 4\}$ in Family A at a single root)

**Hypotheses.** Let $v$ be a root with $cp_{\ge 2}(v) = 0$ (all $y \in N_3(v)$ have $p(y) = 1$), $e(v) = 0$, and suppose every $x \in N_4(v)$ has $m_v(x) \in \{2, 3, 4\}$, $k_v(x) \ge 2$, and every vertex $x \in N_4(v)$ with $\Delta(x) > 0$ has type `(3,4,4)` (i.e., the only types in $N_4(v)$ are `(2,2,2)`, `(3,3,3)`, `(3,4,4)`, `(4,4,4)`). Let $W \subseteq N_4(v)$ be the set of `(3,4,4)` vertices.

**Conclusion.** $|W| \notin \{1, 2, 3, 4\}$.

*(In particular, this kills Family A's `n222=3: (3,4,4)×4, (4,4,4)×11` at a single root, and hence in all mixtures.)*

### Proof

For each $x' \in W$, let $b(x') \in S(x')$ be its unique doubled branch, so $\delta_{x'}(i) = \mathbf{1}_{[i = b(x')]}$ and $\Delta(x') = 1$. Since $W$ is the set of all vertices with $\Delta > 0$, for every $x \in N_4(v)$ and $i \notin S(x)$ we have
$$D_i(x) = |\{x' \in N(x) \cap W : b(x') = i\}|, \qquad \sum_{i=1}^6 D_i(x) = |N(x) \cap W| \le 6 - m_v(x).$$
In particular, if $m_v(x) = 4$, then $\sum_{i=1}^6 D_i(x) \le 2$.

Let $H := G[W]$ be the induced subgraph on $W$. Because every $x' \in W$ has $N_4$-degree $6 - 4 = 2$ and $G$ has girth $6$, we have $\Delta(H) \le 2$ and $H$ contains no $C_3$, $C_4$, or $C_5$. Moreover, if $x_0 x' \in E(H)$, then $S(x_0) \cup S(x') = [6]$ and $|S(x_0)| = |S(x')| = 3$, forcing $S(x') = [6] \setminus S(x_0)$ and hence $b(x') \in [6] \setminus S(x_0)$. Therefore, for every $x_0 \in W$:
$$D(x_0) := \sum_{i \notin S(x_0)} D_i(x_0) = |N(x_0) \cap W| = \deg_H(x_0) \in \{0, 1, 2\}.$$

Fix any $x_0 \in W$. Without loss of generality, $S(x_0) = \{1, 2, 3\}$ and $b(x_0) = 1$, so $f_{x_0} = (2, 1, 1, 0, 0, 0)$. Let $y_1, y_2 \in N(x_0) \cap N_3^{(1)}$ be its two $N_3$-neighbors in branch $1$, and set $A_r := (N(y_r) \cap N_4(v)) \setminus \{x_0\}$ for $r \in \{1, 2\}$. Then:
- $|A_1| = |A_2| = 4$;
- $A_1 \cap A_2 = \emptyset$ (else $x_0 - y_1 - x - y_2 - x_0$ is a $4$-cycle);
- no $x \in A_1 \cup A_2$ is adjacent to $x_0$ (else $x_0 - y_r - x - x_0$ is a $3$-cycle);
- every $x \in A_1 \cup A_2$ has $1 \in S(x)$.

For any $r \in \{1, 2\}$ and $b \in [6]$, write $D_b(A_r) := \sum_{x \in A_r} D_b(x)$. Let $a_2, a_3, a_4$ be the counts of vertices with $m_v = 2, 3, 4$ in $N(y_r) \cap N_4(v) = \{x_0\} \cup A_r$ (so $a_4 \ge 1$ and $a_2 + a_3 + a_4 = 5$). Let $m_4 := a_4 - 1$ and $m_3 := a_3$ be the numbers of $m_v = 4$ and $m_v = 3$ vertices in $A_r$. Since $x_0$ contributes $4 - f_{x_0}(1) = 2$ to $\sum_{i \ne 1} F_i(y_r)$ and each $x \in A_r$ contributes $m_v(x) - f_x(1) \le m_v(x) - 1$:
$$\sum_{i \ne 1} F_i(y_r) \;\le\; 2 + 3(a_4 - 1) + 2 a_3 + a_2 = 2(a_4 + a_3 + a_2) + a_4 - a_2 - 1 = 9 + a_4 - a_2. \tag{4}$$
Set $c_2 := F_2(y_r) - 1$ and $c_3 := F_3(y_r) - 1$. Since $x_0$ contributes $1$ to $F_2(y_r)$ and $1$ to $F_3(y_r)$, we have $c_2 = \sum_{x \in A_r} f_x(2) \ge 0$ and $c_3 = \sum_{x \in A_r} f_x(3) \ge 0$. In particular, at most $c_2$ vertices of $A_r$ contain branch $2$, so at least $(m_4 - c_2)_+$ vertices of $m_v = 4$ in $A_r$ miss branch $2$; by $(\star')$, each such vertex satisfies $D_2(x) \ge (3 - F_2(y_r))_+ = (2 - c_2)_+$. Similarly, each $m_v = 3$ vertex in $A_r$ missing branch $2$ satisfies $D_2(x) \ge (1 - c_2)_+$. The analogous statements hold for branch $3$ (with $c_3$), and for branch $4$: writing $c_4 := F_4(y_r)$, at least $(m_4 - c_4)_+$ vertices of $m_v = 4$ in $A_r$ miss branch $4$, each satisfying $D_4(x) \ge (3 - c_4)_+$.

We establish two local demand lemmas at $y_r$ ($r \in \{1, 2\}$).

**Lemma 2a.** *If $D(x_0) = 0$, then $D_2(A_r) + D_3(A_r) \ge 3$ for each $r \in \{1, 2\}$.*

*Proof of Lemma 2a.* Since $D_4(x_0) = D_5(x_0) = D_6(x_0) = 0$, $(\star')$ at $x_0$ gives $F_4(y_r), F_5(y_r), F_6(y_r) \ge 3$, so $F_4 + F_5 + F_6 \ge 9$. By (4),
$$c_2 + c_3 = F_2(y_r) + F_3(y_r) - 2 \;\le\; (9 + a_4 - a_2) - 9 - 2 = a_4 - a_2 - 2.$$
Hence $a_4 - a_2 \in \{2, 3, 4, 5\}$. By symmetry between branches $2$ and $3$, assume $c_2 \le c_3$.
- *$a_4 - a_2 = 2$:* Then $c_2 = c_3 = 0$ and $a_4 \ge 2$, so $m_4 \ge 1$. Pick any $m_v = 4$ vertex $x_1 \in A_r$; it misses both $2$ and $3$, so $D_2(x_1) \ge 2$ and $D_3(x_1) \ge 2$, contradicting $\sum_i D_i(x_1) \le 2$.
- *$a_4 - a_2 = 3$:* Then $c_2 = 0$, $c_3 \le 1$, and $a_4 \ge 3$, so $m_4 \ge 2$. Every $m_v = 4$ vertex in $A_r$ misses branch $2$ (so $D_2 \ge 2$), and since $m_4 \ge 2 > c_3$, at least one $m_v = 4$ vertex $x_1 \in A_r$ also misses branch $3$ (so $D_3(x_1) \ge 2 - c_3 \ge 1$). Then $D_2(x_1) + D_3(x_1) \ge 3 > 2$, contradiction.
- *$a_4 - a_2 = 4$:* Since $a_4 + a_2 \le 5$, the only possibility is $(a_2, a_3, a_4) = (0, 1, 4)$, so $m_4 = 3$ and $c_2 + c_3 \le 2$.
  - If $c_2 = 0$, all $3$ vertices with $m_v = 4$ miss branch $2$, so $D_2(A_r) \ge 3 \cdot 2 = 6 \ge 3$.
  - If $c_2 = 1$, then $c_3 = 1$, so at least $3 - 1 = 2$ vertices with $m_v = 4$ miss branch $2$ ($D_2(A_r) \ge 2$) and at least $2$ miss branch $3$ ($D_3(A_r) \ge 2$), giving $D_2(A_r) + D_3(A_r) \ge 4 \ge 3$.
- *$a_4 - a_2 = 5$:* Only $(a_2, a_3, a_4) = (0, 0, 5)$, so $m_4 = 4$ and $c_2 + c_3 \le 3$, forcing $c_2 \in \{0, 1\}$.
  - If $c_2 = 0$, $D_2(A_r) \ge 4 \cdot 2 = 8 \ge 3$.
  - If $c_2 = 1$, at least $4 - 1 = 3$ vertices with $m_v = 4$ miss branch $2$, each with $D_2 \ge 1$, so $D_2(A_r) \ge 3$. $\square$

**Lemma 2b.** *If $D(x_0) = 1$, with $D_4(x_0) = 1$ and $D_5(x_0) = D_6(x_0) = 0$, then for each $r \in \{1, 2\}$ at least one of the following holds:*
- *(Total $\ge 3$): $D_2(A_r) + D_3(A_r) + D_4(A_r) \ge 3$;*
- *(Type I): $D_4(A_r) \ge 2$;*
- *(Type II): $D_2(A_r) \ge 1$ and $D_3(A_r) \ge 1$.*
*In particular, $D_2(A_r) + D_3(A_r) + D_4(A_r) \ge 2$ for each $r \in \{1, 2\}$.*

*Proof of Lemma 2b.* By $(\star')$ at $x_0$, $F_5(y_r) \ge 3$, $F_6(y_r) \ge 3$, and $c_4 = F_4(y_r) \ge 2$. By (4),
$$c_2 + c_3 + c_4 = (F_2 + F_3 + F_4) - 2 \;\le\; (9 + a_4 - a_2) - 6 - 2 = a_4 - a_2 + 1.$$
Since $c_4 \ge 2$, we have $a_4 - a_2 \in \{1, 2, 3, 4, 5\}$. By symmetry, assume $c_2 \le c_3$.
- *$a_4 - a_2 = 1$:* Then $c_2 = c_3 = 0$ and $c_4 = 2$, so every vertex in $A_r$ misses both $2$ and $3$. If $a_4 \ge 2$ ($m_4 \ge 1$), an $m_v = 4$ vertex $x_1 \in A_r$ has $D_2(x_1) + D_3(x_1) \ge 4 > 2$, impossible. Thus $a_4 = 1$, $a_2 = 0$, $m_3 = 4$; all $4$ vertices of $m_v = 3$ in $A_r$ have $D_2 \ge 1$ and $D_3 \ge 1$, giving $D_2(A_r) + D_3(A_r) \ge 8 \ge 3$.
- *$a_4 - a_2 = 2$:* Then $c_2 = 0$, $c_3 + c_4 \le 3$, and $a_4 \ge 2$ ($m_4 \ge 1$).
  - If $c_3 = 0$, an $m_v = 4$ vertex $x_1 \in A_r$ misses both $2$ and $3$, giving $D_2(x_1) + D_3(x_1) \ge 4 > 2$, impossible.
  - If $c_3 = 1, c_4 = 2$: if $m_4 \ge 2$, every $m_v = 4$ vertex misses $2$ ($D_2 \ge 2$) and at least $m_4 - 1 \ge 1$ also misses $3$ ($D_3 \ge 1$), giving $D_2 + D_3 \ge 3 > 2$, impossible. Thus $m_4 = 1$, so $(a_2, a_3, a_4) = (0, 3, 2)$ ($m_3 = 3$); since $c_2 = 0$, the unique $m_v = 4$ vertex has $D_2 \ge 2$ and all $3$ vertices of $m_v = 3$ have $D_2 \ge 1$, giving $D_2(A_r) \ge 5 \ge 3$.
- *$a_4 - a_2 = 3$:* Then $c_2 + c_3 + c_4 \le 4$ (so $c_2 + c_3 \le 2$) and $a_4 \ge 3$ ($m_4 \ge 2$).
  - If $c_2 = 0$, all $m_4 \ge 2$ vertices of $m_v = 4$ miss $2$, giving $D_2(A_r) \ge 2 \cdot 2 = 4 \ge 3$.
  - If $c_2 = 1$, then $c_3 = 1$ (and $c_4 = 2$), so at least $m_4 - 1 \ge 1$ vertex of $m_v = 4$ misses $2$ ($D_2(A_r) \ge 1$) and at least $m_4 - 1 \ge 1$ misses $3$ ($D_3(A_r) \ge 1$), giving **Type II**.
- *$a_4 - a_2 = 4$:* Only $(a_2, a_3, a_4) = (0, 1, 4)$, so $m_4 = 3$ and $c_2 + c_3 + c_4 \le 5$. Since $c_2 \le c_3$ and $c_4 \ge 2$, we have $c_2 \in \{0, 1\}$.
  - If $c_2 = 0$, $D_2(A_r) \ge 3 \cdot 2 = 6 \ge 3$.
  - If $c_2 = 1, c_3 = 1$, then $D_2(A_r) \ge 3 - 1 = 2$ and $D_3(A_r) \ge 3 - 1 = 2$, total $\ge 4 \ge 3$.
  - If $c_2 = 1, c_3 = 2$, then $c_4 = 2$, so $D_2(A_r) \ge 3 - 1 = 2$ and $D_4(A_r) \ge 3 - 2 = 1$, total $\ge 3$.
- *$a_4 - a_2 = 5$:* Only $(a_2, a_3, a_4) = (0, 0, 5)$, so $m_4 = 4$ and $c_2 + c_3 + c_4 \le 6$, hence $c_2 \in \{0, 1, 2\}$.
  - If $c_2 = 0$, $D_2(A_r) \ge 4 \cdot 2 = 8 \ge 3$.
  - If $c_2 = 1$, $D_2(A_r) \ge 4 - 1 = 3$.
  - If $c_2 = 2$, then $c_3 = 2$ and $c_4 = 2$, so at least $4 - 2 = 2$ vertices of $m_v = 4$ miss branch $4$, each with $D_4 \ge 1$, giving $D_4(A_r) \ge 2$ (**Type I**). $\square$

**Global completion for $|W| \in \{1, 2, 3, 4\}$.**

**Case A: Some $x_0 \in W$ has $\deg_H(x_0) = 0$.**
WLOG $S(x_0) = \{1, 2, 3\}$ and $b(x_0) = 1$. Since $A_1 \cap A_2 = \emptyset$, Lemma 2a gives
$$\sum_{x \in A_1 \cup A_2} \big(D_2(x) + D_3(x)\big) \;\ge\; 3 + 3 = 6.$$
No $x \in A_1 \cup A_2$ is adjacent to $x_0$ (no $C_3$), and every $x' \in W \setminus \{x_0\}$ contributes $|N(x') \cap (A_1 \cup A_2)| \le 2$ if $b(x') \in \{2, 3\}$, and $0$ otherwise. Thus $|W \setminus \{x_0\}| \ge 6/2 = 3$, immediately ruling out $|W| \in \{1, 2, 3\}$.

For $|W| = 4$, write $W = \{x_0, x_a, x_b, x_c\}$. Achieving total $\ge 6$ forces every $x' \in \{x_a, x_b, x_c\}$ to satisfy $b(x') \in \{2, 3\}$ and $N(x') \cap N_4(v) \subseteq A_1 \cup A_2$. If two vertices in $\{x_a, x_b, x_c\}$ were adjacent—say $x_a \sim x_b$—then $x_a \in N(x_b) \cap N_4(v) \subseteq A_1 \cup A_2$ and $x_b \in N(x_a) \cap N_4(v) \subseteq A_1 \cup A_2$, so both $S(x_a)$ and $S(x_b)$ would contain branch $1$, giving $|S(x_a) \cup S(x_b)| \le 3 + 3 - 1 = 5 < 6$, contradicting the clique rule. Hence $H$ has no edges at all: $\deg_H(x') = 0$ for all $x' \in W$.

Since $b(x_a), b(x_b), b(x_c) \in \{2, 3\}$, by pigeonhole two of them share the same doubled branch, say $b(x_a) = b(x_b) = 2$. Applying the exact same argument to $x_a$ (which has $\deg_H(x_a) = 0$ and doubled branch $2$) forces all three vertices of $W \setminus \{x_a\} = \{x_0, x_b, x_c\}$ to have their doubled branches in $S(x_a) \setminus \{2\}$, which does not contain $2$—contradicting $b(x_b) = 2$.

**Case B: Every $x \in W$ has $\deg_H(x) \ge 1$.**
Because $|W| \le 4$, $\Delta(H) \le 2$, $\delta(H) \ge 1$, and $H$ is $\{C_3, C_4\}$-free, $H$ must be one of $K_2$ ($|W|=2$), $P_3$ ($|W|=3$), $P_4$ ($|W|=4$), or $2 K_2$ ($|W|=4$). In every case, pick a degree-$1$ vertex $x_1 \in W$ (so $D(x_1) = 1$), WLOG $S(x_1) = \{1, 2, 3\}$, $b(x_1) = 1$, and let $x_2$ be its unique $H$-neighbor, so $S(x_2) = \{4, 5, 6\}$ and WLOG $b(x_2) = 4$. Let $A_1, A_2$ be the $4$-sets at $y_1, y_2 \in N(x_1) \cap N_3^{(1)}$, and for $b \in \{2, 3, 4\}$ set
$$C_b := D_b(A_1) + D_b(A_2) = \sum_{x' \in W,\, b(x') = b} |N(x') \cap (A_1 \cup A_2)|.$$
Note that $x_1$ contributes $0$ to $C_2 + C_3 + C_4$ (since $b(x_1) = 1$), and $x_2$ contributes at most $1$ to $C_4$ (since its neighbor $x_1$ is not in $A_1 \cup A_2$) and $0$ to $C_2, C_3$. By Lemma 2b, $C_2 + C_3 + C_4 \ge 2 + 2 = 4$.
1. *$H \cong K_2$ ($x_1 - x_2$):* $C_2 + C_3 + C_4 \le 1 < 4$, contradiction.
2. *$H \cong P_3$ ($x_1 - x_2 - x_3$):* Here $S(x_3) = \{1, 2, 3\}$, and $x_3$'s neighbor $x_2$ has $1 \notin S(x_2)$, so $x_2 \notin A_1 \cup A_2$; hence $x_3$ contributes at most $1$. Thus $C_2 + C_3 + C_4 \le 1 + 1 = 2 < 4$, contradiction.
3. *$H \cong P_4$ ($x_1 - x_2 - x_3 - x_4$):* Here $S(x_3) = \{1, 2, 3\}$ and $S(x_4) = \{4, 5, 6\}$. Both neighbors $x_2, x_4$ of $x_3$ miss branch $1$, so neither lies in $A_1 \cup A_2$, and $x_3$ contributes $0$. Since $x_2$ contributes $\le 1$ and $x_4$ contributes $\le 2$, we get $C_2 + C_3 + C_4 \le 1 + 0 + 2 = 3 < 4$, contradiction.
4. *$H \cong 2 K_2$ ($x_1 - x_2$, $x_3 - x_4$):* Since $x_3 \sim x_4$, we have $S(x_3) \cap S(x_4) = \emptyset$ and $S(x_3) \cup S(x_4) = [6]$. Thus $b(x_3) \ne b(x_4)$, and WLOG $1 \in S(x_3)$, $1 \notin S(x_4)$. Because $x_4 \notin A_1 \cup A_2$, $x_3$ contributes at most $1$ to $C_{b(x_3)}$, while $x_4$ contributes at most $2$ to $C_{b(x_4)}$, and $x_2$ contributes at most $1$ to $C_4$. Hence $C_2 + C_3 + C_4 \le 1 + 1 + 2 = 4$.
   By Lemma 2b, $D_2(A_r) + D_3(A_r) + D_4(A_r) \ge 2$ for each $r \in \{1, 2\}$; since the sum is $\le 4$, equality $= 2$ must hold for both $r = 1$ and $r = 2$, so each $r$ satisfies either **Type I** ($D_4(A_r) \ge 2$) or **Type II** ($D_2(A_r) \ge 1, D_3(A_r) \ge 1$):
   - *(Type I, Type I):* Requires $C_4 \ge 4$. Since $b(x_3) \ne b(x_4)$, at most one of $\{x_3, x_4\}$ has doubled branch $4$, so $C_4 \le 1 + 2 = 3 < 4$, contradiction.
   - *(Type I, Type II):* Requires $C_4 \ge 2$, $C_2 \ge 1$, $C_3 \ge 1$. Since $x_2$ contributes $\le 1$ to $C_4$ and $0$ to $C_2, C_3$, the two vertices $\{x_3, x_4\}$ must contribute positively to all three branches $\{2, 3, 4\}$, impossible since they have only two doubled branches $b(x_3), b(x_4)$.
   - *(Type II, Type II):* Requires $C_2 \ge 2$ and $C_3 \ge 2$. Since $x_2$ contributes $0$ to $C_2, C_3$, we must have $\{b(x_3), b(x_4)\} = \{2, 3\}$. Then $C_{b(x_3)}$ receives contribution only from $x_3$, which is at most $1 < 2$, contradiction.

Every case leads to a contradiction; hence $|W| \notin \{1, 2, 3, 4\}$. $\square$

---

## Theorem 3 (Exact 6-Cycle Identity, Reverse `(6-LP)`, and Exact $N_1$-Coupling for $e = 0$ Roots)

### Part 3A: Exact 6-cycle identity and reverse `(6-LP)` (for mixtures and Family B)

**Hypotheses.** $G$ is any $6$-regular graph of girth $6$ (no $L(G)^4$ or $N_5 = \emptyset$ assumption needed). For any root $v$, let $c_6(v) = \sum_{y \in N_3(v)} \binom{p(y)}{2}$ be the number of $6$-cycles containing $v$. Let:
- $P_2^{\text{same}}(v)$ be the number of triples $(i, \{y_1, y_2\}, w)$ with $i \in [6]$, $w \in N_3(v)$, and $y_1, y_2 \in N(w) \cap N_3(v)$ distinct such that $d(u_i, y_1) = d(u_i, y_2) = 2$;
- $Q_2(v)$ be the number of triples $(i, \{y_1, y_2\}, w)$ with $i \in [6]$, $w \in N_2(v) \setminus N_2^{(i)}$, and $y_1, y_2 \in N(w) \cap N_3(v)$ distinct such that $d(u_i, y_1) = d(u_i, y_2) = 2$.

**Conclusions.**
1. At every root $v \in V(G)$:
   $$\sum_{u \in N_1(v)} c_6(u) \;=\; 2 c_6(v) + \sum_{x \in N_4(v)} \sum_{i=1}^6 \binom{f_x(i)}{2} + P_2^{\text{same}}(v) + Q_2(v). \tag{6-loc}$$
2. Summing over all $v \in V(G)$ gives the exact global identity:
   $$4 \sum_{v \in V(G)} c_6(v) \;=\; \sum_{v \in V(G)} \left[\sum_{x \in N_4(v)} \sum_{i=1}^6 \binom{f_x(i)}{2} + P_2^{\text{same}}(v) + Q_2(v)\right]. \tag{6-eq}$$
3. If every $y \in N_3(v)$ has $p(y) \le 3$, then:
   - $P_2^{\text{same}}(v) = 0$ whenever $e(v) \le 1$, and in general $P_2^{\text{same}}(v) \le 3 \binom{e(v)}{2}$ (or $\le \binom{e(v)}{2}$ if $cp_2(v) = cp_3(v) = 0$);
   - $Q_2(v) \le \binom{cp_2(v) + cp_3(v)}{2} + \binom{cp_3(v)}{2}$ (in particular $Q_2(v) = 0$ if $cp_2 + cp_3 \le 1$, and $Q_2(v) \le \binom{cp_2(v)}{2}$ if $cp_3(v) = 0$).

   Consequently, whenever every root has $p(y) \le 3$, the following **reverse global LP inequality** holds (and forward `(6-LP)` is also strictly sharpened by replacing $X_{\text{ov}} = \sum(w-k)$ with $\sum_{x,i} \binom{f_x(i)}{2}$):
   $$4 \sum_{v \in V(G)} c_6(v) \;\le\; \sum_{v \in V(G)} \left[\sum_{x \in N_4(v)} \sum_{i=1}^6 \binom{f_x(i)}{2} + 3 \binom{e(v)}{2} + \binom{cp_2(v) + cp_3(v)}{2} + \binom{cp_3(v)}{2}\right]. \tag{6-LP-rev}$$

### Proof of Part 3A

1. Fix $v \in V(G)$ and $u_i \in N_1(v)$. Partition the $6$-cycles containing $u_i$:
   - *Containing $v$:* Every $6$-cycle through $v$ contains exactly two vertices of $N_1(v)$, so summed over $i = 1, \dots, 6$ these contribute exactly $2 c_6(v)$.
   - *Avoiding $v$:* Any $6$-cycle $C$ through $u_i$ with $v \notin V(C)$ has the form $u_i - z_1 - y_1 - w - y_2 - z_2 - u_i$. Since $N(u_i) = \{v\} \cup N_2^{(i)}$, we have $z_1, z_2 \in N_2^{(i)}$ distinct. Since $N_2(v)$ is independent (girth $6$) and $N(z_r) \cap N_1(v) = \{u_i\}$, we have $y_1, y_2 \in N_3(v)$ with $d(u_i, y_1) = d(u_i, y_2) = 2$, and $y_1 \ne y_2$ (else $u_i - z_1 - y_1 - z_2 - u_i$ is a $C_4$). Moreover $z_1, z_2$ are uniquely determined by $y_1, y_2$ and $i$ (by $C_4$-freeness). The opposite vertex $w \in N(y_1) \cap N(y_2)$ lies in $N_2(v) \cup N_3(v) \cup N_4(v)$; it cannot lie in $N_2^{(i)}$ (else $w = z_1$ and $w = z_2$, contradiction). Thus $w$ lies in one of three disjoint sets:
     - $w \in N_4(v)$: the map $C \mapsto (w, \{y_1, y_2\})$ is a bijection onto pairs $(w, \{y_1, y_2\})$ with $w \in N_4(v)$ and $\{y_1, y_2\} \subseteq \{y \in N(w) \cap N_3(v) : d(u_i, y) = 2\}$ (conversely, any such $\{y_1, y_2\}$ has distinct $N_2^{(i)}$-parents $z_1, z_2$ because $z_1 = z_2$ would form a $C_4$ with $w$, yielding a unique simple $6$-cycle through $u_i$ avoiding $v$). Count: $\sum_{w \in N_4(v)} \binom{f_w(i)}{2}$.
     - $w \in N_3(v)$: the same bijection gives triples $(i, \{y_1, y_2\}, w)$ counted by $P_2^{\text{same}}(v)$ (again $z_1 \ne z_2$ by $C_4$-freeness).
     - $w \in N_2(v) \setminus N_2^{(i)}$: the same bijection gives triples $(i, \{y_1, y_2\}, w)$ counted by $Q_2(v)$ (again $z_1 \ne z_2$ by $C_4$-freeness, and $w \notin \{z_1, z_2\}$ since $w \notin N_2^{(i)}$).
   Summing over $i = 1, \dots, 6$ proves (6-loc).

2. Since $G$ is $6$-regular, $\sum_{v \in V(G)} \sum_{u \in N_1(v)} c_6(u) = 6 \sum_{v \in V(G)} c_6(v)$. Summing (6-loc) over all $v \in V(G)$ and subtracting $2 \sum_v c_6(v)$ gives (6-eq).

3. For $P_2^{\text{same}}(v)$: each triple $(i, \{y_1, y_2\}, w)$ uses an unordered pair $\{w y_1, w y_2\}$ of distinct edges in $E(N_3(v))$ (none exist if $e(v) \le 1$, so $P_2^{\text{same}}(v) = 0$). Each unordered pair of edges in $E(N_3(v))$ determines at most one $2$-edge path $y_1 - w - y_2$, and the number of branches $i$ with $d(u_i, y_1) = d(u_i, y_2) = 2$ is $|B(y_1) \cap B(y_2)| \le |B(y_1)| = p(y_1) \le 3$ (and $= 1$ when $cp_2 = cp_3 = 0$). Hence $P_2^{\text{same}}(v) \le 3 \binom{e(v)}{2}$.

   For $Q_2(v)$: in any triple $(i, \{y_1, y_2\}, w)$, both $y_1$ and $y_2$ are adjacent to $w \in N_2(v) \setminus N_2^{(i)}$ and to a vertex in $N_2^{(i)}$, so both are $cp_{\ge 2}$ vertices. By $C_4$-freeness, a fixed unordered pair $\{y_1, y_2\}$ of $cp_{\ge 2}$ vertices shares at most one common parent $w \in N_2(v)$ (say in branch $j$). Then any valid $i \ne j$ must lie in $(B(y_1) \setminus \{j\}) \cap (B(y_2) \setminus \{j\})$, which has size at most $\min(p(y_1) - 1,\, p(y_2) - 1)$. This minimum is $2$ if $p(y_1) = p(y_2) = 3$, and at most $1$ otherwise. Summing over all $\binom{cp_2 + cp_3}{2}$ unordered pairs of $cp_{\ge 2}$ vertices gives $Q_2(v) \le \binom{cp_2 + cp_3}{2} + \binom{cp_3}{2}$. Substituting into (6-eq) gives (6-LP-rev). $\square$

**Impact of (6-LP-rev) on Family B (`cp2 = 2, e = 0`):**
In the original forward `(6-LP)`, Family B's `cp2 = 2, e = 0` profiles had large positive slack ($4 c_6 - X_{\text{ov}} = 8 - 2 = +6$), allowing them to subsidize Family A and `cp2 = 1` profiles in mixtures. Under `(6-LP-rev)`, both `cp2=2, n222=0: (3,2,3,1)×8, (3,4,4)×2` and `cp2=2, n222=0: (3,2,3,1)×6, (3,3,4,1)×2` have LHS $= 8$ and RHS $\le 2 + 0 + \binom{2}{2} = 3$ (**a $-5$ deficit**), so they can no longer exist alone and now *require* subsidy in `(6-LP-rev)` from profiles with $\sum \binom{f}{2} > 4 c_6$ or $e \ge 2$.

---

### Part 3B: Exact $N_1$-coupling for every $e(v) = 0$ root (Families A and B)

**Hypotheses.** Let $v$ be any root with $e(v) = 0$ and $N_5(v) = \emptyset$ (in a $6$-regular girth-$6$ graph with $L(G)^4$ complete; arbitrary $cp_2, cp_3$).

**Conclusions.** For every $i \in \{1, \dots, 6\}$, writing $u_i \in N_1(v)$:
1. $N_3(u_i) = A_i \sqcup B_i$, where $A_i = N_2(v) \setminus N_2^{(i)}$ ($25$ vertices) and $B_i = \{x \in N_4(v) : i \in S(x)\}$.
2. The lateral edge set inside $N_3(u_i)$ is exactly $E(N_3(u_i)) = \{ab \in E_{44}(v) : i \in S(a) \cap S(b)\}$, so
   $$e(u_i) = |\{ab \in E_{44}(v) : i \in S(a) \cap S(b)\}|, \qquad \sum_{i=1}^6 e(u_i) = \sum_{x \in N_4(v)} (6 - m_v(x))(k_v(x) - 3) = R(v).$$
3. $N_4(u_i) = C_i \sqcup D_i$, where $C_i = N_3(v) \setminus N_3^{(i)}$ and $D_i = \{x \in N_4(v) : i \notin S(x)\}$. Both $C_i$ and $D_i$ are independent sets, so $G[N_4(u_i)]$ is **bipartite**, and every $x \in D_i$ has $m_{u_i}(x) = 6 - m_v(x)$.
4. If in addition $cp_{\ge 2}(v) = 0$, then for every $r \ge 2$,
   $$cp_r(u_i) = |\{x \in N_4(v) : f_x(i) = r\}|.$$

### Proof of Part 3B

Fix $i \in [6]$. Let us determine the exact distance layers from $u_i$:
- $N_0(u_i) = \{u_i\}$, and $N_1(u_i) = \{v\} \cup N_2^{(i)}$ (since $N_1(v)$ is independent by girth $6$).
- $N_2(u_i)$ consists of all neighbors of $N_1(u_i)$ outside $\{u_i\} \cup N_1(u_i)$: the neighbors of $v$ other than $u_i$ are $N_1(v) \setminus \{u_i\}$, and the neighbors of $N_2^{(i)}$ other than $u_i$ are $N_3^{(i)}$ (since $N_2(v)$ is independent and no vertex of $N_2^{(i)}$ is adjacent to $N_1(v) \setminus \{u_i\}$ by $C_4$-freeness). Thus $N_2(u_i) = (N_1(v) \setminus \{u_i\}) \sqcup N_3^{(i)}$.
- $N_3(u_i)$ consists of all neighbors of $N_2(u_i)$ outside $B_2(u_i)$:
  - The neighbors of $N_1(v) \setminus \{u_i\}$ outside $B_2(u_i)$ are precisely $A_i = N_2(v) \setminus N_2^{(i)}$ (each vertex of $A_i$ lies in $N_2(v)$ and is not in $N_2^{(i)}$, hence not in $B_2(u_i)$).
  - Because $e(v) = 0$, every $y \in N_3^{(i)}$ has neighbors only in $N_2(v) \cup N_4(v)$. Its neighbors in $N_2^{(i)}$ lie in $N_1(u_i) \subseteq B_2(u_i)$; any neighbor in $N_2(v) \setminus N_2^{(i)}$ already belongs to $A_i$; and its neighbors in $N_4(v)$ are precisely those $x \in N_4(v)$ with $d(u_i, x) = 3$, i.e. $B_i = \{x \in N_4(v) : i \in S(x)\}$ (which is disjoint from $B_2(u_i)$ and $A_i$).
  This proves Conclusion 1.

- For Conclusion 2: $A_i \subseteq N_2(v)$ is independent (girth $6$), and there are no edges between $A_i \subseteq N_2(v)$ and $B_i \subseteq N_4(v)$. Hence $E(N_3(u_i)) = E(B_i) = \{ab \in E_{44}(v) : i \in S(a) \cap S(b)\}$. Summing $e(u_i)$ over $i = 1, \dots, 6$ and using $S(a) \cup S(b) = [6]$ (so $|S(a) \cap S(b)| = k_v(a) + k_v(b) - 6 = (k_v(a) - 3) + (k_v(b) - 3)$) and $|N(x) \cap N_4(v)| = 6 - m_v(x)$ gives
  $$\sum_{i=1}^6 e(u_i) = \sum_{ab \in E_{44}(v)} |S(a) \cap S(b)| = \sum_{x \in N_4(v)} (6 - m_v(x))(k_v(x) - 3) = R(v).$$

- For Conclusion 3: Since $N_5(u_i) = \emptyset$, $N_4(u_i) = V(G) \setminus B_3(u_i) = (N_3(v) \setminus N_3^{(i)}) \sqcup (N_4(v) \setminus B_i) = C_i \sqcup D_i$. Here $C_i \subseteq N_3(v)$ is independent because $e(v) = 0$, and $D_i$ is independent because no edge $xx' \in E_{44}(v)$ can have $i \notin S(x)$ and $i \notin S(x')$ (by $S(x) \cup S(x') = [6]$). Hence $G[N_4(u_i)]$ is bipartite with parts $C_i, D_i$. For every $x \in D_i$, all $6 - m_v(x)$ of its $N_4(v)$-neighbors lie in $B_i \subseteq N_3(u_i)$ (since $D_i$ is independent) and all $m_v(x)$ of its $N_3(v)$-neighbors lie in $C_i \subseteq N_4(u_i)$ (since $i \notin S(x)$); thus $m_{u_i}(x) = 6 - m_v(x)$.

- For Conclusion 4: Assume $cp_{\ge 2}(v) = 0$. Every $z \in A_i$ has no neighbor in $N_3^{(i)}$ (since every $y \in N_3^{(i)}$ has its unique $N_2(v)$-parent in $N_2^{(i)}$) and has a unique neighbor in $N_1(v) \setminus \{u_i\}$, so $p_{u_i}(z) = 1$. Every $x \in B_i$ has no neighbor in $N_1(v) \setminus \{u_i\}$ and has $|N(x) \cap N_3^{(i)}| = f_x(i)$ neighbors in $N_3^{(i)}$, so $p_{u_i}(x) = f_x(i)$. Counting vertices in $N_3(u_i)$ with $p_{u_i} = r$ gives $cp_r(u_i) = |\{x \in N_4(v) : f_x(i) = r\}|$. $\square$

### Immediate neighbor-profile consequences of Part 3B
- **For Family A's `n222=3: (3,4,4)×4, (4,4,4)×11`** (second independent kill if no $e \ge 2$ profile survives): $\sum_{i=1}^6 e(u_i) = R = 10$, forcing $\max_i e(u_i) \ge 2$ (and $\sum_{i=1}^6 cp_2(u_i) = 4$, $cp_3(u_i) = 0$).
- **For Family B's `cp2 = 2` profiles** (`(3,2,3,1)×8, (3,4,4)×2`, etc.) and `cp2 = 1, n222 = 0: (3,3,4,1)×4, (3,4,4)×3`: since $e(v) = 0$ and $k_v(x) = 3$ for all $x \in N_4(v)$, we have $R(v) = 0$, forcing **$e(u_i) = 0$ for all six neighbors $u_i \in N_1(v)$** (so these profiles cannot be adjacent to *any* $e \ge 1$ root!).
- **For Family B's `P4`**: $e(\text{P4}) = 0$ and $R(\text{P4}) = 5$, forcing $\sum_{i=1}^6 e(u_i) = 5$ (so every P4 root must be adjacent to an $e \ge 1$ root, and if all $e \ge 1$ roots have $e = 1$, five of its six neighbors must have $e = 1$).
