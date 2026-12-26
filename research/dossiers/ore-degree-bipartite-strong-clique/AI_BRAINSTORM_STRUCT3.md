# STRUCT3: New Structural Inequalities to Beat 0.298044 (Bipartite Ore-Degree Strong Cliques)

Baseline (`NOTE_ore_beta.md`): functional induction limit $\beta^* \approx 0.298044$ (one-step $0.299054$; two-step certified $2982/10000$).
Setup: $H \subseteq G$ bipartite on $X \sqcup Y$, $E(H)$ clique in $L(G)^2$, $\sigma = \sigma_G(H)$, $\Delta = \Delta(H) = t\sigma$, root $v \in X$ of $H$-degree $\Delta$, $A = N_H(v) \subseteq Y$, $C = N_G(v) \setminus A = C_X \sqcup C_Y$, $B = V \setminus N_G[v] = B_X \sqcup B_Y$, $F = H[B]$, $E = |E(F)| = \varepsilon\sigma^2$, $\Delta_F = \Delta(F) = d\sigma$, $H_{AB} := \sum_{x \in B_X} h_x = |E_H(A, B_X)|$, $\Pi_X := |E_G(A, B_X) \setminus E(H)|$, $\Pi_Y := |E_G(A, B_Y)|$, $\Pi = \Pi_X + \Pi_Y$.

---

## (c) Equality Analysis at the 0.298044 Extremum
At the functional-induction extremum ($t \approx 0.4327$, $s = 1 - t \approx 0.5673$, $d \approx 0.3607$, $\varepsilon \approx 0.0834$, $u_F = d/s \approx 0.6358 > 1/2$, $S \approx 0.0577$, $\Pi \approx 0.0308$):
1. **Level-2 ($F$) contradiction (NEW-1):** At $u_F = d/s \approx 0.6358 > 1/2$, KMP bounds $H_{AB}(F) \le \Delta_F^2 = 0.4042\sigma_F^2$, whereas $|E_G(A_F, B_F)| = H_{AB}(F) + \Pi_F \le \Delta_F(\sigma_F - \Delta_F) = 0.2316\sigma_F^2$. They cannot be tight simultaneously.
2. **Degree-profile clash on $B_X$ vs $B_Y$:** Equality in Step 2 ($p = 0.3081, q = 0.6919$) forces every active $x \in B_X$ to have $h_x = q\Delta \approx 0.2994\sigma$, $f_x = p\Delta \approx 0.1333\sigma$ ($|B_X| \approx t/q \approx 0.6254\sigma$), while Step 1 forces $f_y = d \approx 0.3607\sigma = 2.71 f_x$ ($|B_Y| \approx \varepsilon/d \approx 0.2312\sigma$) and $g_y = |N_G(y) \cap A| \approx 0.1333\sigma$. This clashes in **two** independent ways:
   - **Pairwise $B_Y$ overlap:** $g_{y_1} + g_{y_2} \approx 0.267\sigma < \Delta$, so every pair $y_1, y_2 \in B_Y$ misses some $a \in A$, forcing $|N_F(y_1) \cup N_F(y_2)| \le |N_G(a) \cap B_X| \approx \Delta$, hence $\sum_{x \in B_X} f_x^2 \ge 2|B_Y|E - \Delta|B_Y|^2 \approx 0.0154\sigma^3$, contradicting $\sum f_x^2 \le \Delta(E - S) \approx 0.0111\sigma^3$.
   - **Second root $v_F$ in $F$:** $|A_F| = \Delta_F \approx 0.3607\sigma$ forces either (if $v_F \in B_Y$) $H_1 + E_1 = \sum_{x \in A_F}(h_x + f_x) \le \Delta\Delta_F \approx 0.156\sigma^2$ (clashing with $H_F \le E_1$ in $F$), or (if $v_F \in B_X$) $|B_Y| \ge \Delta_F = 0.3607\sigma$ (clashing with average $f_y = E_1/\Delta_F \le 0.231\sigma$).
3. **Forced non-empty $C$:** $|E_H(A)| \le \Delta^2 \approx 0.1873\sigma^2$ while $|E_H(A)| + |E_H(C)| = t(1-t) - \Pi \approx 0.2147\sigma^2$, forcing $|C|/\sigma \ge 0.0633$ and $\deg_G(v)/\sigma \approx 0.496$.

---

## (d) Explicit $\deg_G(v)$ & Identity $H_{AB} + \Pi \le \Delta(\sigma - \Delta)$ (NEW-1)
- **VALID (100% rigorous, 2-line proof):**
  $$H_{AB} + \Pi = |E_H(A, B_X)| + |E_G(A, B_X) \setminus E(H)| + |E_G(A, B_Y)| = |E_G(A, B)| \le \sum_{a \in A} \deg_G(a) \le \Delta(\sigma - \deg_G(v)) \le \Delta(\sigma - \Delta).$$
  Combining $H_{AB} \le \min(\Delta^2,\; \Delta(\sigma - \Delta) - \Pi)$ with $\Pi \ge k E^2/(H_{AB} + E)$ ($k = \Delta/\Delta_F \ge 1$) gives $u := H_{AB} + E$ satisfying $u^2 - (A + E)u + k E^2 \le 0$ ($A := \Delta(\sigma - \Delta)$), forcing feasibility $E \le A/(2\sqrt{k} - 1)$ and the closed-form bound:
  $$|E(H)| \le \min\!\left(A + E - \frac{k E^2}{\Delta^2 + E},\;\; \frac{A + E + \sqrt{(A + E)^2 - 4 k E^2}}{2}\right).$$
  - **Numerical fixed point (NEW-1 alone):** **$\beta^* \approx 0.29727$** (down $-0.00077$ from $0.29804$; drops $F(0.635)$ from $0.2591 \to 0.2531$; peak $t \approx 0.430$).
- **Explicit $\deg_G(v)$ alone without a $C$-penalty:** Keeping $c = |C|/\sigma$ in $|E_H(A)| \le \min(\Delta^2, \Delta(\sigma-\Delta-|C|)-\Pi)$ + $|E_H(C)| \le \Delta|C|$ achieves the exact same maximum as NEW-1 (worst case $c = \max(0, 1 - 2t - \Pi/(t\sigma))$).
- **Naive $\sigma_F \le \sigma - \deg_G(v)$: FALSE (counterexample).** Take $F = K_{a,b}$ on $(F_X, F_Y)$, pick $x_0 y_0 \in E(F)$, add $C_Y$ adjacent to $v$ in $G \setminus E(H)$ (clique in $G \setminus E(H)$) and to $F_X \setminus \{x_0\}$ in $H$. Every $H$-edge $cx_1$ meets $xy \in E(F)$ via $x_1 y \in E(F)$ (and meets $va$ via $vc$), yet $x_0, y_0$ have $0$ $G$-neighbors in $C_Y$, so $\sigma_F$ does not drop by $|C_Y|$.

---

## (b) Exploit $Y$-Side: Pairwise $B_Y$ Union Bound + Joint $B_X$ Bound (NEW-2)
- **VALID (100% rigorous).** Three elementary components:
  1. **Joint $(h_x, \bar{g}_x, f_x)$ bound on $B_X$:** For every $x \in B_X$, $(h_x, \bar{g}_x)$ lies in the trapezoid $\{h, \bar{g} \ge 0,\; h \le \Delta - f_x,\; h + \bar{g} \le \Delta\}$ ($f_x \le \Delta_F$). Checking its 4 vertices gives, for any $p \in (0,1)$, $q = 1 - p$:
     $$(h_x + \bar{g}_x) f_x \le \Delta p^2 h_x + b(p)\bar{g}_x + \Delta q^2 f_x, \qquad b(p) := \max\!\big((1 - q^2)\Delta_F,\; 2p\Delta - p^2\Delta^2/\Delta_F\big) \le \Delta_F.$$
     (At the extremum, $b(p) \approx 0.217\sigma$ vs $\Delta_F \approx 0.361\sigma$, cutting the $\Pi_X$ coefficient by 40%.)
  2. **Proportional split (SUPER-AMGM):** For any partition $B_Y = \bigsqcup_k B_Y^k$ with $f_x^{(k)} = |N_F(x) \cap B_Y^k|$, multiplying the joint bound by $f_x^{(k)}/f_x$ and summing over $x \in B_X$ yields per-block $Q_k := \sum_{y \in B_Y^k} g_y f_y \ge \frac{\Delta E_k^2}{H_k + E_k} - b(\frac{E_k}{H_k+E_k})\Pi_{X,k}$ with $\sum_k H_k \le H_{AB}$ and $\sum_k \Pi_{X,k} \le \Pi_X$.
  3. **Pairwise $B_Y$ union bound:** Fix $\theta \in (0, \Delta/2)$, $\phi \in (\Delta/2, \Delta_F]$, $\tau := \Pi_X/(\Delta - 2\theta)$ (or case-split on $\Pi_X \gtrless \tau(\Delta - 2\theta)$). Let $A_{\text{good}} = \{a \in A : \bar{d}_a \le \tau\}$ ($|A_{\text{good}}| > 2\theta$ by Markov) and partition $B_Y = B_Y^{\text{hi}} \sqcup U \sqcup V$ where $B_Y^{\text{hi}} = \{g_y \ge \theta\}$, $U = \{g_y < \theta,\; f_y \ge \phi\}$, $V = \{g_y < \theta,\; f_y < \phi\}$. For every $y_1, y_2 \in U$, $g_{y_1} + g_{y_2} < 2\theta < |A_{\text{good}}|$, so $\exists a \in A_{\text{good}} \setminus (N_G(y_1) \cup N_G(y_2))$, forcing $N_F(y_1) \cup N_F(y_2) \subseteq N_G(a) \cap B_X$ and $f_{y_1} + f_{y_2} - |N_F(y_1) \cap N_F(y_2)| \le \Delta + \tau$. Summing over $U \times U$ and using $\sum_x (f_x^{(U)})^2 \le \sum_x (\Delta - h_x) f_x^{(U)} = \Delta(E_U - S_U)$ plus $|U| \in [E_U/\Delta_F, E_U/\phi]$ gives:
     $$c_U(\phi, \tau) E_U^2 \le \Delta(E_U - S_U), \qquad c_U(\phi, \tau) := \max\!\left(0,\; \min\!\left(\frac{2\Delta_F - \Delta - \tau}{\Delta_F^2},\; \frac{2\phi - \Delta - \tau}{\phi^2}\right)\right).$$
     Meanwhile $P_{\text{hi}} \ge \frac{\theta}{\Delta_F} E_{\text{hi}}$ and $P_V \ge Q_V/\phi$ (and $\Pi_{X,U} = \Pi_{X,\text{hi}} = 0$ is optimal since $b(p) \le \Delta_F$).
- **Numerical effect:** Raises $\Pi$ at the old extremum from $0.03083 \to 0.03171$ ($+0.00088$, immune to $\Pi_X \ge 0$). Combined with NEW-1 (fast weak-duality relaxation): **$\beta^* \approx 0.29693$** (peak shifts to $t \approx 0.448$; tight numerical optimization over $(\theta, \phi, \tau)$ slightly lower).
- **Direct $g_y + f_y \le \sigma - \deg_G(x)$:** VALID, but **slack** at the extremum ($0.494\sigma < 0.567\sigma$), giving zero gain.

---

## (a) Second Root: Maximiser $v_F \in V(F)$ of $\Delta(F)$ (NEW-3) & Re-Rooting in $Y$
- **Re-rooting/averaging at $a \in A \subseteq Y$ (FP-style): DOES NOT IMPROVE (verified).** Tracking $\mathcal{F}(\Delta_X/\sigma, \Delta_Y/\sigma)$ in 2D gives only $0.29801$ (adversary puts one high-degree vertex in $B_X$ or keeps $t_X = t_Y$). Averaging $|E(F_a)|$ over $a \in A$ gives $\frac{1}{\Delta}\sum_{a\in A} |E(F_a)| \le \frac{1}{\Delta}\sum_{x\in B_X} h_x(\Delta - h_x) + |E_H(C)| \approx 0.0577 + 0.0274 = 0.0851 > 0.0834 = E$, and $\Delta(F_a)$ can reach $\Delta$ via $C$, yielding $\Phi \approx 0.304 > 0.298$.
- **Second root $v_F \in V(F)$ with $\deg_F(v_F) = \Delta_F$: VALID (100% rigorous) and HUGE.** Inside $G_F = G[V(F)]$, let $A_F = N_F(v_F)$ ($|A_F| = \Delta_F$), $E_1 := |E_F(A_F)| \ge H_F := |E_F(A_F, B_F)|$. Two exhaustive cases:
  - **Case 1 ($v_F \in B_Y$, so $A_F \subseteq B_X$):** Split $B_X = A_F \sqcup (B_X \setminus A_F)$ with $H_1 = \sum_{x \in A_F} h_x$, $H_2 = H_{AB} - H_1$, $E_1 = \sum_{x \in A_F} f_x$. Since $h_x + f_x \le \Delta$ for all $x \in A_F$:
    $$H_1 + E_1 \le \Delta \Delta_F, \qquad S \le \frac{H_1 E_1}{H_1 + E_1} + \frac{H_2 (E - E_1)}{H_2 + E - E_1}, \qquad H_F \le E_1.$$
    (Completely immune to $\Pi_X$! Adversary cannot simultaneously keep $H_F$ large in $F$ and $H_1/E_1 = q/p$ in $H$.)
  - **Case 2 ($v_F \in B_X$, so $A_F \subseteq B_Y$):** Let $s_0 = |N_G(v_F) \cap A|$, $\delta = \Delta - s_0 \ge 0$. Every $y \in A_F$ has $g_y \ge \delta$; set $\tilde{g}_y := g_y - \delta \ge 0$, $\tilde{P}_1 := \sum_{y \in A_F} \tilde{g}_y$. Then $P_1 = \Delta_F \delta + \tilde{P}_1$, $Q_1 \le \delta E_1 + \Delta_F \tilde{P}_1$, AND for every $y \in A_F$: $\deg_{G_F}(v_F) + \deg_{G_F}(y) \le \sigma - s_0 - g_y = \sigma - \Delta - \tilde{g}_y$, summing to:
    $$|E_F(A_F)| + |E_F(C_F)| \le \Delta_F(\sigma - \Delta - \Delta_F) - \tilde{P}_1 - \Pi_F, \qquad H_F \le E_1.$$
    Combined with SUPER-AMGM + Joint $B_X$ on $B_Y = A_F \sqcup (B_Y \setminus A_F)$, Case 2 collapses to $\le 0.2945$ at the extremum!
- **Numerical fixed point (NEW-1 + NEW-3, $N=400$ converged):** **$\beta^* \approx 0.29675$** (governed by Case 1; Case 2 $\le 0.2945$).
