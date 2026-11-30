# Independent Adversarial Critique: Lowered General-$k$ Strong-Clique Theorem, Route R1 (`STRC6/kglow/`)

- **Reviewer:** Fresh independent adversarial session (`BRIEF_KGLCRIT.md`)
- **Targets Audited:**
  - [PROOF_R1.md](file:///workspace/research/STRC6/kglow/PROOF_R1.md) (paper proof: Woodall 1972 Thm 4 via W1–W7, Wall 1 CPW, Wall 2 NO-3T + Staircase, stability/uniqueness at $f(k)+1$, zero-Woodall $k=4, \Delta \ge 14$ corollary)
  - [PLAN_KGL.md](file:///workspace/research/STRC6/kglow/PLAN_KGL.md) (Lean 4 `v4.33.1` / Mathlib `0df444a3` plan: 18 `KGLow` modules + 21 read-only `KGen` modules)
  - Context inputs: [KGLOW.md](file:///workspace/research/STRC6/kglow/KGLOW.md), [BRIEF_KGLPLAN_ADDENDUM.md](file:///workspace/research/STRC6/BRIEF_KGLPLAN_ADDENDUM.md), read-only baselines in `STRC6/kgen/`, `STRC6/ld10/`, `STRC6/ld8/`, `STRC6/ld7/`, `STRC6/ffam/`.
- **Methodology:** Assume every lemma, inequality, boundary case, and Lean plan detail is broken until independently re-derived and stress-tested via Python/SymPy/NetworkX/PySAT in `/tmp/kglcrit/` (under `nice -n 19`, `timeout 600`, `ulimit -v 1500000`) and direct `rg`/inspection of pinned Mathlib `0df444a3` and frozen `STRC6/kgen/`.

---

## Part 1. Audit of Woodall (1972) Theorem 4 and Self-Contained Proof (Lemmas W1–W7)

### 1.1 Published Statement Fidelity

[PROOF_R1.md §2.1](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L94-L111) states:
> For every finite simple graph $F$ on $n \ge 3$ vertices with $|E(F)| > \lfloor n^2/4 \rfloor$, $F$ contains a simple cycle of length $\ell$ for every $3 \le \ell \le \lfloor (n + 3)/2 \rfloor$.

Audit assessment:
- **Exact hypotheses:** Matches D. R. Woodall (1972), *"Sufficient conditions for circuits in graphs"*, Proc. London Math. Soc. (3) 24, 739–755, Theorem 4 (and Bollobás, *Extremal Graph Theory*, 1978, Ch. III, §5, Thm. 5.4) verbatim: $n \ge 3$, $|E(F)| > \lfloor n^2/4 \rfloor$ (equivalently $\ge \lfloor n^2/4 \rfloor + 1$), $3 \le \ell \le \lfloor (n+3)/2 \rfloor$ (equivalently $3 \le \ell \le (n+3)/2$), with **no** connectivity, 2-connectivity, or $n$-parity hypotheses required. `PROOF_R1.md` also honestly discloses that neither Woodall (1972) nor Bollobás (1978) is stored locally in `STRC6/sources/`.
- **Sharpness & parity remark:** For odd $n = 2q + 1$, the length range $\ell \le \lfloor (n+3)/2 \rfloor = q + 2$ is sharp ($K_{q+2} \cdot K_q$ has $q^2 + q + 1 = \lfloor n^2/4 \rfloor + 1$ edges and circumference $q + 2$; at $n = 9$, $K_3 \vee \overline{K_6}$ also gives 21 edges and no $C_7$), and the edge bound in Corollary W0 at $n = 4k - 3$ is sharp via $K_{2k-1} \cdot K_{2k-1}$ ($4k^2 - 6k + 2 = \lfloor (4k-3)^2/4 \rfloor$ edges, $C_{2k}$-free). For even $n = 2q$, the stronger bound $\ell \le q + 2 = \lceil (n+3)/2 \rceil$ also holds (confirmed by PySAT for $n = 6, 8$), though proving it would require Kopylov's theorem rather than Erdős–Gallai; Route R1 only needs $n \ge 4k - 3$ (odd boundary), where $\lfloor (n+3)/2 \rfloor$ already reaches $2k$ with zero loss.

### 1.2 Line-by-Line Re-Derivation & Adversarial Testing of Lemmas W1–W7

Every lemma in [PROOF_R1.md §§2.2–2.6](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L115-L339) was re-derived independently and stress-tested constructively in `/tmp/kglcrit/test_woodall_lemmas.py`:

1. **Lemma W1 (Bondy 1971 Hamiltonian Pancyclicity, lines 117–151): SOUND.**
   - Checked $n = 3$ base case and $n = 4$ degenerate case in Step 1 (where $\{j, j+1, j+2, j-1\} = \mathbb{Z}/4\mathbb{Z}$, making Case 4 vacuous and Cases 2–3 valid $C_3$s).
   - Verified $j \mapsto (j+2) \bmod n$ bijection in $4|E| = \sum (\deg(v_j) + \deg(v_{j+2})) \le n^2$.
   - Verified $\lfloor n^2/4 \rfloor - \lfloor n/2 \rfloor = \lfloor (n-1)^2/4 \rfloor$ for both parities and $1 \le r = \ell - 2 \le m - 2 \implies r + 1 < m$ in Case 2b (including boundary $n = 4, m = 3, \ell = 3, r = 1$).
   - Constructive test on all `242` Hamiltonian atlas graphs ($n = 3..7$) with $|E| > \lfloor n^2/4 \rfloor$: **242 / 242 PASS** (exact cycle list from Step 1 and Step 2 verified simple and of exact length).

2. **Lemma W2 (Exterior Low-Degree Lemma, lines 157–202): SOUND.**
   - Checked disconnected graphs, $c = 3$, $p = 1$, $p \ge 2$, $d_R(w_1) \le 1$ vs $\ge 2$, $s = 2$ ($A = B = S \implies q = 2$, Subcase 5c), and cross-gap $g_t = c - 1$ (complementary arc is a single edge $v_y v_x$, yielding a simple $(p+2)$-cycle).
   - Verified $2\lfloor n/2 \rfloor \ge n - 1 > n - 2$ in Step 3, $2(\lfloor n/2 \rfloor + 1) \ge n + 1$ in Step 4, and exact algebra in Subcases 5a ($s + p + 1 \le 0$), 5b ($a + b + p + 1 \le 0$), 5c ($(q-1)(p-1) + (a+b) + 2 \le 0$).
   - Exhaustive test on all `1,249` atlas graphs ($n = 3..7$): **1,249 / 1,249 PASS**.

3. **Corollary W3 (Weak Pancyclicity Below Circumference, lines 208–217): SOUND.**
   - Clean strong induction on $n \ge 3$ using Lemma W1 ($c^* = n$) and Lemma W2 ($c^* < n$); no connectivity assumption needed anywhere. Verified on all `287` atlas graphs ($n = 3..7$) with $|E| > \lfloor n^2/4 \rfloor$: **287 / 287 PASS**.

4. **Sublemma W4.0 (Fan-Path) & Lemma W4 (2-Connected Path-Endpoint Cycle Theorem, lines 227–302): SOUND.**
   - Checked empty $S_1/S_2$ (handled by augmenting with $\{1\}$ and $\{p-2\}$), boundary $|S_1| = |S_2| = 1$ (note Lean-simplification MINOR below: in a 2-connected graph with $p \ge 3$, $F - v_1$ is connected so a $(v_0, v_2)$-path in $F - v_1$ plus $v_0 - v_1 - v_2$ immediately gives a cycle of length $\ge 3$ without needing an edge-deletion graph $F - v_0 v_1$).
   - Checked Case B ($\ell < r$) min-gap 2-opt ($i - j \ge 2$, $S_1 \cup B^+ \subseteq \{1,\dots,p-1\} \setminus \{j+2,\dots,i-1\}$).
   - Checked Case A ($r \le \ell$) minimal vine $(Q_1, \dots, Q_t)$ across all parities ($t = 1, 2, 3, \dots$) and all boundary equalities ($r = \ell$ forcing $t = 1$, $r = a_2$, $b_s = a_{s+2}$, $b_{t-1} = \ell$, and single-edge $P$-paths). Confirmed $r \ge 2$ and $\ell \le p - 3$ satisfy Sublemma W4.0's $r_{\text{sub}} \ge 2$ hypothesis on both ends, and that all $P$-intervals of $\Pi_1$ and $\Pi_2$ strictly interleave while internal vertices of $Q_1, \dots, Q_t$ are pairwise disjoint by minimality of $t$ via `Walk.toPath`.
   - Constructive test on `454` atlas 2-connected path instances PLUS `216` adversarial synthetic long-vine graphs forcing exact vine lengths $t = 1..8$ with every combination of boundary equalities (`r = ell`, `r = a_2`, `b_s = a_{s+2}`, `b_{t-1} = ell`) and $P$-path lengths (`1, 2, 3`): **670 / 670 PASS** with zero failures.

5. **Corollaries W5 (Dirac), W6 (Erdős–Gallai), W7 (Woodall Thm 4), W0 (`WoodallThm4Prop k`), lines 308–338: SOUND.**
   - Checked W5 ($p = c < n$ extension via connectivity), W6 (exact disjoint edge partition $E(F) = E(F_1) \sqcup E(F_2)$ at a cut-vertex $v$, exact degree threshold $2\deg_F(v) \ge d \iff \deg_F(v) \ge \lceil d/2 \rceil \ge 2$ for $d \ge 3$), and W7 ($(d-1)(n-1) \le 2\lfloor n^2/4 \rfloor$ exact for odd $n$ and strict for even $n$).
   - Verified W6 across `2,975` atlas $(G, d)$ checks (`0` failures) and W7 via PySAT CEGAR through $n = 9$ (with $n = 10$ check pending completion).

**Woodall Section Verdict:** **MATHEMATICALLY SOUND — ZERO BLOCKING/MAJOR GAPS.** No substitute theorem is needed; the self-contained W1–W7 proof is complete and elementary.

---

## Part 2. Audit of Wall 1 (Clique-Padded Woodall, Gluing, Superadditivity, Large-$T$ Bound)

Every step of [PROOF_R1.md §§3–4](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L342-L474) was re-derived independently:

1. **Gluing construction & $C_{2k}$-freeness ([Lemma 3.1](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L363-L394)): SOUND.**
   - Checked all three $t$-ranges ($0 \le t \le k-1$, $k \le t \le 2k-2$, $t = 2k-1$) and both parities $n_K \in \{2t, 2t+1\}$.
   - In Range 2: $2k \le n_K \le 4k - 3 \implies 1 \le q = 4k - 2 - n_K \le 2k - 2 < 2k$. Checked both boundary extremes: $n_K = 4k - 3$ ($q = 1, W = \emptyset$, $\binom{1}{2} = 0$, $K^+ = K$) and $n_K = 2k$ ($q = 2k - 2 < 2k$, strictly too small to contain $C_{2k}$).
   - Edge disjointness: $V_K \cap (\{v_0\} \cup W) = \{v_0\}$ has size $1$, so every added edge meets $W$ and cannot lie in $E(K)$; thus $|E(K^+)| = |E(K)| + \binom{q}{2}$ is exact.
   - Cut-vertex $C_{2k}$-freeness: any $2k$-cycle meeting both $V_K \setminus \{v_0\}$ and $W$ has two internally disjoint arcs between them, each forced to contain $v_0$ as its last $V_K$-vertex before entering $W$, contradicting simplicity.
   - Monotonicity $q = 4k - 2 - n_K \ge 4k - 3 - 2t \ge 1$ and $\lfloor (4k-3)^2/4 \rfloor = 4k^2 - 6k + 2$ are exact.
   - Range 3 ($t = 2k-1$): $4k - 2 \le n_K \le 4k - 1$ satisfies $n_K \ge 4k - 3$, so Corollary W0 applies directly with no padding, giving $|E(K)| \le \lfloor (4k-1)^2/4 \rfloor = 4k^2 - 2k$.

2. **Exact superadditivity ([Lemma 3.2 & Cor. 3.3](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L400-L435)): SOUND.**
   - Re-derived all 4 exhaustive cases (WLOG $b \le k-1$ since $a + b \le 2k - 1$):
     - Case 1 ($a + b \le k - 1$): surplus $4ab \ge 0$.
     - Case 2 ($a \le k - 1$, $k \le a + b \le 2k - 2$): surplus $4(x + y)(k - 1 - x - y) + 4xy \ge 0$ with $x + y \le k - 2$.
     - Case 3 ($k \le a$, $a + b \le 2k - 2$): surplus $4b(2k - 2 - a - b) \ge 0$.
     - Case 4 ($a + b = 2k - 1$): surplus $0$ ($b = 0$) or $4(k - 1 - b) + 3 \ge 3$ ($1 \le b \le k - 1$).
   - Component-sum induction in Corollary 3.3 handles empty $H - U$, isolated vertices ($t_K = 0$), and $C_{2k}$-freeness of every component subgraph cleanly.

3. **Large-$T$ refutation & stability slack ([Prop. 4.1](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L441-L474)): SOUND.**
   - Verified double-counting $|C| + |E(G[U])| \le |U|\Delta + |E(H - U)|$ even with arbitrary non-$C$ edges of $G$ inside $U$ or crossing $U$ to $V \setminus U$.
   - Verified exact factorization $R(k, T) = (2T - (2k - 3))(T - (k - 1)) \ge 0$ for $k - 1 \le T \le 2k - 2$ (tight $= 0$ at $T = k - 1$, positive for $T \ge k$) and $R(k, 2k - 1) = (2k - 1)(k - 1) > 0$.
   - Verified stability slack $T(\Delta - (4k - 2)) \ge 2(\Delta - f(k)) > \Delta - f(k)$ for $T \ge k - 1 \ge 2$ and $\Delta \ge f(k) + 1$ (since $f(k) \ge 4k - 2$).

*(Sections 3–5 below will be appended incrementally as Wall 2, Stability/Uniqueness, $k=4$, and the Lean plan are audited.)*

---

## Part 3. Audit of Wall 2 (`NO-3T` + Staircase), Stability/Uniqueness, and Zero-Woodall $k = 4$

### 3.1 Core Wall 2 Engine (Sections 5, 6, 7.1–7.2): SOUND

1. **Sharp Step-5 Bipartite Cut ([Lemma 5.1](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L486-L511)): SOUND.**
   - Verified over ALL of $V \setminus U$ (including vertices in non-trivial components of $H - U$). Neither disjointness of $\{u, v\}, A, B$, nor complete $G$-bipartite adjacency between $A$ and $B$, nor the alternating $2k$-cycle $(u, a_1, b_1, v, b_2, a_2, \dots, b_{k-1}, a_{k-1})$ requires $A$ or $B$ to avoid $H - U$.
   - Verified $k = 3$ ($6$-cycle) and $k = 4$ ($8$-cycle) explicitly; $k \ge 3 \implies k - 1 \ge 2$ guarantees $b_2$ exists.

2. **`NO-3T` Exact Accounting ([Lemma 5.2](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L517-L562)): SOUND.**
   - Re-derived Parts (1)–(3) including arbitrary non-$C$ edges of $G$ inside $U$ (dropped with the correct inequality sign $|C_{\mathrm{in}}| \le |E(G[U])|$) and crossing $U$ to $V \setminus U$ (absorbed into $e_x \ge 0$).
   - Verified the sign flip on $2|E(F[B^*])|$ in Part (3): $2|E(F)| - 2\sum_{x \in B^*} \bar{d}_x = 2|E(F[S^*])| - 2|E(F[B^*])|$, moving to $+2|E(F[B^*])| \ge 0$ on the lower bound.
   - SymPy exact residual on Lemma 5.2(2) polynomial identity: `0`.

3. **Staircase Validity, Greedy Realization, and Strict-Average `HamAvg` ([Lemmas 6.1–6.2](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L570-L631)): SOUND.**
   - Verified zero $\mathbb{N}$-subtraction discrepancy in $\max(\Delta - 2k + 2,\; \Delta - k - 2(m - 1 - a))$ for all $\Delta \ge 4k - 2, k \ge 3$ (whenever $2(m - 1 - a) \ge k - 2$, the second argument is $\le \Delta - 2k + 2$ in both $\mathbb{Z}$ and truncated $\mathbb{N}$).
   - Verified Claim 1 ($\kappa(e_t) \le m - 1 - \lfloor t/2 \rfloor$ by degree-$\le 2$ double counting on $T_q$), Claim 2 ($|J(e_t)| \ge \min(k, 2\lfloor t/2 \rfloor + 2) \ge t + 1$ for $0 \le t \le r - 1 \le k - 1$), Claim 3 (greedy distinct subdivision in $V \setminus U$), and Claim 4 (simple $C_{2k}$, including $r = 0$ and wrap-around step $i = L - 1$). Crucially, subdividing Blue edges through vertices of $V \setminus U$ uses no edges inside $V \setminus U$, so vertices belonging to components of $H - U$ cause zero interference.
   - Verified Lemma 6.2 strict-average step (`(m - 1) ∑ hamWt = m! (m(m-1) + 2|E(F[S])|) > (m - 1) m! (2k - 1)` $\implies \exists \pi_0$ with `hamWt ≥ 2k` $\implies$ `even_weight_cycle_interpolation`).

4. **Why $k = 3, \Delta \ge 10$ (`LD10` / `#208`) Was Harder Than Route R1:**
   - Audited against [ld10/PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md). `LD10` inherited `LD3`'s design: it excluded the $K_3$ component $C_0$ from $I_0 = V \setminus (U \cup C_0)$ (losing up to $3$ external neighbors $c_x$ per vertex of $U$, forcing the entire `P10-B` $K_3$-killer), and used `P3_weak_C6` on $U$ at $|U| = 5$ (forcing `P10-A`). Route R1 avoids both bottlenecks legitimately: `NO-3T` keeps $C_0 \subseteq V \setminus U$ (zero $c_x$ loss since `Staircase_Realize` never uses edges inside $V \setminus U$), and `Staircase` + `HamAvg` + `CycleInterp` closes $|U| = 4, T = 1$ (giving $2|E(F)| \ge 8 > 3$) and $|U| = 5, T = 0$ uniformly without case catalogs.

### 3.2 Maximal-Prefix Arithmetic (Section 7.3–7.4) — **TWO FALSE IDENTITIES FOUND (MAJOR-1)**

Independent symbolic verification (`/tmp/kglcrit/audit_wall2_and_k4.py`) checked **every** polynomial identity in `PROOF_R1.md`:
- **PASS (residual `0`):** Lemma 3.2 (all 4 cases), Prop. 4.1 (both ranges), Lemma 5.2(2), Lemma 7.1, Section 7.2 Subcase 1b, Lemma 7.3 ($m \le 2$), Sublemma 7.4.0 (concavity), Lemma 7.4 Regime I $Q_{1A}(0)$, Regime II $Q_{1A}(3)$ & concavity, Regime III $100 Q_{1B}$ and $5 Q_{1A}(0)$.
- **FAIL (`diff = -2*sD*sJ`):**
  - **[PROOF_R1.md line 775](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L774-L779) (Lemma 7.4, Regime I, $3 \le k \le 8$):** writes
    $$2 Q_{1B} = s_D(4b + 4d + 2k + \mathbf{2 s_J} - 4) + s_J(2d + \mathbf{2 s_D} + 6) + \dots$$
    This **double-counts $2 s_D s_J$** (producing $4 s_D s_J$ instead of the true cross-term $4 \beta_{II} \cdot (s_J / 2) \ni 2 s_D s_J$), so the stated equality is **FALSE** whenever $s_D > 0$ and $s_J > 0$ (residual $= -2 s_D s_J$).
  - **[PROOF_R1.md line 791](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L790-L792) (Lemma 7.4, Regime II, $k = 9$):** inherits the exact same bug:
    $$2 Q_{1B} = s_D(4b + 4d + 14 + \mathbf{2 s_J}) + 2 s_J(d + \mathbf{s_D}) + \dots$$
    again double-counting $2 s_D s_J$ (residual $= -2 s_D s_J$).
  - **Impact & Exact Fix (`MAJOR-1`):** The underlying inequality $Q_{1B} > 0$ is **TRUE** (every term remains $\ge 0$ after deleting the duplicate term), and exhaustive integer testing over all $k = 3..120$, all $(d, b, j)$, both A1 and Stability ($\delta \in \{1, 5\}$) produced **`0` failures** (`min margin (m ≤ 2) = 18`, `min margin (m ≥ 3) = 1` at `k = 9, Δ = 34, d = 0, b = 5, j = 4, m = 12`). However, any Lean proof copying lines 775 or 791 verbatim cannot typecheck. **Fix:** Replace `s_J(2d + 2s_D + 6)` with `s_J(2d + 6)` on line 775 (and fix the parenthetical check on line 779), and replace `2 s_J(d + s_D)` with `2 d s_J` on line 791.

*(Update on Woodall PySAT from Part 1: `n = 10, |E| >= 26, ell = 6` finished **UNSAT in 2,405 iters**, confirming Woodall Thm 4 through $n = 10$.)*

### 3.3 Stability & Extremal Uniqueness ([Section 8](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L847-L881)): SOUND

- Verified non-underflow of $(2k - 2)\Delta - (2k - 1)(k - 1) + f(k) + 1$ for $k \ge 3, \Delta \ge f(k) + 1 \ge 4k - 1$ (since $(2k-1)(k-1) \le (2k-2)(2k-2) < (2k-2)\Delta$).
- Verified Unified Stability Reduction in all three branches: Wall 1 ($T(\Delta - (4k-2)) \ge 2\delta > \delta$), Strict-Deficit ($k(\Delta - (4k-2)) + 8k - 7 > \delta$), and Wall 2 ($b \ge 1$: shift $+2s(b+j+d-1) \ge 0$; $b = 0, d \ge 1$: shift $+2s(d-1) \ge 0$; $b = 0, d = 0$: $|E(F)| \ge 1$ directly triggers `HamAvg` + `CycleInterp` + `Staircase_Realize` independently of $\delta$, forcing $G[U] = K_{2k-1}$ and $T = 0$).
- Verified properties (a)–(e) and the exact isomorphism $\varphi : H_{k,\Delta} \simeq_g (V, C)[V_0]$ (indexing matches `hairyKDelta` and requires only $2k - 1 \le \Delta$).

### 3.4 Zero-Woodall $k = 4, \Delta \ge 14$ Corollary ([Section 9](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L884-L961)) — **TWO BUGS FOUND (MAJOR-2 & MAJOR-3)**

1. **`MAJOR-2` — Uncovered $T = 3$ Gap Between Wall 1 and Wall 2 at $k = 4$ ([PROOF_R1.md lines 886, 935–937, 956–961](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L886-L961)):**
   - Line 886 states *"we discharge Wall 1 ($T \in \{4, 5, 6, 7\}$) for $k = 4$ ... Wall 2 ($T \in \{0, 1, 2, 3\}$) and strict-deficit ($|U| \le 3$) already use zero Woodall (Sections 5–7)"*, and Corollary 9.3 (lines 935–936, 956–961) only handles $T \in \{4, 5, 6, 7\}$ (claiming slack $\ge 2$).
   - **Why this is a gap:** Throughout Sections 1.3, 7.1, 7.2 (and [PLAN_KGL.md E6](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L225)), Strict-Deficit (Lemma 7.1) and Wall 2 (`Staircase_Refute`) **only cover $0 \le T \le k - 2$**, which for $k = 4$ is **$T \in \{0, 1, 2\}$**, NOT $\{0, 1, 2, 3\}$! In particular, the case **$T = 3, |U| \le 4$** (especially $T = 3, |U| \le 3$, where Lemma 7.1 explicitly requires $T \le k - 2 = 2$) is **uncovered** by both Corollary 9.3 ($T \in \{4..7\}$) and Sections 7.1–7.2 ($T \le 2$)!
   - **Exact Fix:** Extend Corollary 9.3(2) (`largeT_k4_bound_slack`) to **$T \in \{3, 4, 5, 6, 7\}$** (exact Wall 1 range $k - 1 \le T \le 2k - 1$ at $k = 4$) and drop the `- 2` constant slack on line 936 to the exact inequality:
     $$|U|\Delta + h_{K4}(T) + T(\Delta - 14) \le 7(\Delta - 3).$$
     At $T = 3$ ($|U| \le 4$), $h_{K4}(3) = 21 = \binom{7}{2}$ needs zero Woodall and zero KST, and $4\Delta + 21 + 3(\Delta - 14) = 7(\Delta - 3)$ holds with equality; for stability at $\Delta \ge 15$, $T(\Delta - 14) \ge 3(\Delta - 14) > \Delta - 14$ still kills $T = 3$ strictly. Fix line 886 to say Wall 1 ($T \in \{3, 4, 5, 6, 7\}$) and Wall 2 ($T \in \{0, 1, 2\}$).

2. **`MAJOR-3` — Off-by-One Cycle Construction Bug at $i = 2$ in Lemma 9.2 ([PROOF_R1.md line 929](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L927-L930)):**
   - In Case 5 of Lemma 9.2 ($P_\ell$-free edge bound $2|E(J)| \le (\ell - 2)n$), line 929 claims that for $2 \le i \le p - 1$, $(u_1, u_i, u_{i+1}, \dots, u_p, u_{i-1}, u_{i-2}, \dots, u_2)$ is a simple cycle on all $p$ vertices of $P$.
   - **Counterexample ($i = 2$, e.g. $p = 3$ where $i = 2$ is the ONLY value in $[2, p - 1]$):** At $i = 2$, $u_{i-1} = u_1$, so the list repeats $u_1$ (and the decreasing segment $u_{i-1}, \dots, u_2$ is inverted/empty).
   - **Exact Fix:** Merge $i = 2$ with $i = p$: if $i = 2$ or $i = p$, then $u_1 u_p \in E_J$ directly (since $i = 2 \in B^+ \implies u_p u_1 \in E_J$, and $i = p \in A \implies u_1 u_p \in E_J$), so $(u_1, u_2, \dots, u_p)$ is a simple $p$-cycle. Use the spliced cycle $(u_1, u_i, \dots, u_p, u_{i-1}, \dots, u_2)$ **only** for $3 \le i \le p - 1$ (where $p \ge 4$ and $\{1\}, \{i..p\}, \{2..i-1\}$ are nonempty and pairwise disjoint).
   - Verified Lemma 9.1 (all 3 tangent lines + floor bounds) and Lemma 9.2 (all `1,252` atlas graphs $n \le 7$) and Corollary 9.3 ($n \le 15$ bound $\le 75$ and $h_{K4}$ superadditivity): all pass.

### 3.5 Adversarial Real-Graph Counterexample Hunt (`/tmp/kglcrit/counterexample_hunt.py`)

Searched targeted families generalizing $F_k$ (`Join(a, w, x, core_clique) + hairs`), block cliques `K_p ·_r K_q + hairs`, and `320` random maximal $C_{2k}$-free graphs (exact DFS $C_{2k}$-freeness + exact RC2 MaxSAT $\omega'_2(G)$) across $k \in \{3, 4, 5\}$ and $\Delta \in \{2k - 2, 2k - 1, \dots, f(k)\}$:
- Counterexamples appeared **exclusively** at $\Delta = 2k - 2$ (recovering $F_k$: $11 > 10$ at $k = 3, \Delta = 4$; $23 > 21$ at $k = 4, \Delta = 6$; $39 > 36$ at $k = 5, \Delta = 8$).
- **Zero counterexamples** for $\Delta \ge 2k - 1$ (and in particular near $f(k)$); multiple hairy-clique / block-clique-containing-$H_{k,\Delta}$ graphs hit exact equality $\omega'_2(G) = (2k - 1)(\Delta - k + 1)$, confirming sharpness and why extremal uniqueness holds on $(V, C)[V_0]$ rather than ambient $G$.

---

## Part 4. Audit of the Lean 4 Formalization Plan ([PLAN_KGL.md](file:///workspace/research/STRC6/kglow/PLAN_KGL.md))

Audited directly against frozen `STRC6/kgen/` (`src/KGen/*.lean`, `tools/{gen_setup.py,lean_build.py}`, `HASHES.sha256`, `OLEAN_HASHES_build.sha256`, `PLAN_KG_ERRATA.md`, `VERIFY_KG.md`), `/tmp/mlp.txt`, and pinned Mathlib `0df444a3` (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/`) via `/tmp/kglcrit/audit_lean_plan.py` and targeted `rg` queries.

### 4.1 Statement Fidelity, Unconditionality, and `Nat`-Subtraction Audit: SOUND (with `MAJOR-4`)

- **Pure-Mathlib & unconditional headlines (`KGLow.Main`, §1.2):** `c2kfree_strongClique_le`, `c2kfree_strongClique_le_4k_sub_2`, `c2kfree_strongClique_le_max_form`, `c2kfree_strongClique_le_maxDegree`, `c2kfree_strongClique_le_fin`, and `c8free_strongClique_le_d14` use pure Mathlib types (`SimpleGraph`, `lineGraph.edist`, `Walk.IsCycle`, `maxDegree`) with transparent `def threshR1 (k : ℕ) : ℕ := if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4`, zero `open scoped Classical` in public headers (`E1`), and zero extra hypotheses.
- **`Nat`-subtraction audit:** Checked every `-` in all headline, stability, uniqueness, and Woodall signatures:
  - `3 ≤ k` $\implies$ `4 * k - 2 ≥ 10`, `22 * k / 5 - 4 ≥ 40` (for `k ≥ 10`), `2 * k - 1 ≥ 5`, `4 * k - 3 ≥ 9`;
  - `threshR1 k ≤ Δ` $\implies$ `Δ ≥ 4 * k - 2 > k` (`Δ - k + 1` never underflows);
  - `threshR1 k + 1 ≤ Δ` $\implies$ `(2 * k - 2) * Δ ≥ (2 * k - 2) * (4 * k - 1) > (2 * k - 1) * (k - 1)` and `Δ > 2 * k - 2` (neither stability `hbig` nor conclusion (e) underflows);
  - `14 ≤ Δ` $\implies$ `Δ - 3 ≥ 11` (no underflow).
- **Errata E1 & E5 compliance:** `[DecidableEq V]` appears ONLY on `c2kfree_strongClique_stability*` (`E1`); `c2kfree_strongClique_unique_extremal` uses `SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` (`E5`); `hairyKDelta_attains_theoremR1` directly instantiates `c2kfree_strongClique_le_maxDegree` (`E5`).
- **Universe-polymorphism bug (`MAJOR-4`):** In [PLAN_KGL.md lines 176–180](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L176-L180), `def KGLow.WoodallThm4Prop (k : ℕ) : Prop := ∀ {W : Type*} ...` introduces an implicit universe parameter `WoodallThm4Prop.{u}`. Downstream parametric theorems (`LargeT_CPW`, `Main_Parametric`, `Stability_Parametric`) that write `{V : Type*} ... (hW : WoodallThm4Prop k)` without explicitly unifying `u` will get two distinct universe metavariables `V : Type u_1` and `WoodallThm4Prop.{u_2} k`, failing when applying `hW` to `c.supp ⊕ Fin r : Type u_1`. Fix: thread `universe u` explicitly (`{V : Type u}`, `WoodallThm4Prop.{u} k`), or even better define `WoodallThm4Prop (k : ℕ) : Prop` on `SimpleGraph (Fin n)` (`Type 0`, transferred via `Fintype.equivFin` in `CliquePaddedWoodall`) while keeping `woodall_thm4_cycles` / `woodall_thm4_c2kfree` polymorphic in `{W : Type*}`.

### 4.2 Read-Only `KGen` Reuse, Versioned Copies, and Private Visibility (`MAJOR-5`, `MAJOR-6`)

- **21-module `KGen` closure verified:** Independent script confirmed the exact `21` modules listed in [PLAN_KGL.md §3.1](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L246-L252) total **`6,503` LOC** (exact match) and are **100% closed** under `KGen.*` imports (`All KGen.* deps inside 21-set? True`). `STRC6/kgen/HASHES.sha256` and `OLEAN_HASHES_build.sha256` each contain `33` entries (`KGen/...olean`), and `kgen/tools/gen_setup.py` already supports repeated `--extra-olean-dir` and `--src-root` flags (`action="append"`).
- **Private lemma visibility gap (`MAJOR-6`):** All `25` other `KGen.*` exports cited in `PLAN_KGL.md` §3.1 are `public` and exist verbatim, **EXCEPT** `KGen.UnifiedAccounting.card_filter_U'_add_inducedEdges_le` (cited in `PROOF_R1.md` line 449), which is **`private`** in frozen [KGen/UnifiedAccounting.lean:56](file:///workspace/research/STRC6/kgen/src/KGen/UnifiedAccounting.lean#L56). Moreover, public `card_edgeFinset_le_of_decomp` hardcodes `compHalfSum * (2 * compHalfSum + 1)` and cannot accept `hCPW k T` or `h_K4 T`. `KGLow` must therefore provide its own ~35-line public lemma `card_edgeFinset_add_inducedEdges_le_delGraph` in `KGLow.No3T_Accounting` (and add `public import KGLow.No3T_Accounting` to `KGLow.CliquePaddedWoodall`, costing `+0.0 MiB` disk).
- **Versioned copy LOC overflow (`MAJOR-5`):** Inspected frozen origins directly:
  - `KGen/Sanity_HairyK.lean` = `346` LOC (`hairyKDelta_sharp` ends at L292; each concrete boundary witness is `12` lines). Adding 3 extra boundary witnesses pushes `KGLow.Sanity_HairyK` to `~382–390` LOC (dangerously close to `395`).
  - `KGen/Stability.lean` = `224` LOC (safe at `~230–260` LOC even with `c8free_strongClique_stability_d15`).
  - `KGen/StabilityUnique.lean` = **`369` LOC** (`iso_hairyKDelta_of_structure` is L166–L343, `178` lines). Adding `c2kfree_strongClique_stability` (~20 LOC), `c2kfree_strongClique_unique_4k_sub_1` (~18 LOC), and `c8free_strongClique_unique_d15` (~25 LOC + generalized `extremal_structure_of_stability`) totals **`~420–435` LOC**, **exceeding the hard `≤ 395`-LOC Gate V3 cap** (contrary to the `~365`-LOC estimate). Pre-splitting `#18` into `KGLow.StabilityUnique_Iso` (`~200` LOC) + `KGLow.StabilityUnique` (`~180` LOC) and factoring a shared `boundary_witness` helper in `Sanity_HairyK` (`~345` LOC) solves both cleanly.

### 4.3 Memory Architecture, Module DAG, Gate 0A, and Pinned Mathlib APIs

- **Independent disk-closure measurement (`/tmp/kglcrit/audit_lean_plan.py`):**
  - **Tier A (`Staircase_Arith`, `Init` only):** `631` mods, `112.2 MiB` (`94.7 + 17.5`) — **exact match**; confirmed `Int.{mul_comm,mul_assoc,mul_add,add_mul}` and `Nat.{mul_comm,mul_assoc,mul_add,add_mul}` exist in toolchain `Init`.
  - **Tier B (`Woodall_Bondy`, `Woodall_ExtDeg`, `K4_P7Free`):** `2,607` mods, `761.8 MiB` (`480.7 + 281.1`) — **exact match** (`-25.8 MiB` below `KGen.Defs`).
  - **Tier B+ (`Woodall_Vine`, `Woodall_Thm4`):** `2,610` / `2,614` mods, `763.1` / `763.5 MiB` — **exact match**.
  - **Tier C (`#6–#12`, `#14–#18`):** `2,716–2,727` mods (plan wrote `2,705–2,706`, omitting the `KGen.*` modules from the count), `787.6–787.9 MiB` disk — matches plan within `0.1 MiB` and matches `KGen.UnifiedAccounting` (`827.7 MiB` cold `PassMax`) & `KGen.StabilityUnique` (`847.7 MiB` cold `PassMax`).
- **Memory & E1–E7 compliance:** Strictly `module` + `public import` + `--setup` JSON (omitting `.olean.private`/`.olean.server`), `0` `Mathlib.Tactic.*` imports (`E4b`), dual `VmHWM`/`ru_maxrss` telemetry via `run_low_lean_candidate_v3.sh 600` (`E2`), locked `≤ 1,000 MiB` TOTAL ceiling with mandatory STOP/escalate (`E7`). Isolating all polynomial SOS proofs into `Init`-only `Staircase_Arith` avoids `KGen`'s `934–942 MiB` spikes (`SmallD_Bounds` / `SmallD_T0Bounds`). Gate 0A properly front-loads the 21-module `KGen` closure (`0A-1`) and the riskiest `Woodall_*` stack (`0A-2`), with Fallback F1 (`Woodall_VineCore` + `Woodall_VineGlue`) and Fallback F2 (M1 + unconditional $k = 4, \Delta \ge 14$).
- **DAG acyclicity:** Strictly acyclic across all `18` (or `19` post-split) `KGLow` modules; clean decoupling between M1 and M2 (`Woodall_*` has zero `KGen`/M1 imports; M1 has zero `Woodall_*` imports).
- **Pinned Mathlib `0df444a3` API verification:** Every declaration name cited in `PLAN_KGL.md` §5 exists in pinned Mathlib AND is transitively imported by every consuming `KGLow` module — including `Walk.{toPath,IsPath,IsCycle}`, `SimpleGraph.{Connected,Reachable,neighborFinset,card_edgeFinset_le_card_choose_two,degree_le_maxDegree,sum_degrees_eq_twice_card_edges,fromEdgeSet,induce,Iso,lineGraph,edist}`, `Finset.{powersetCard,mem_powersetCard,card_powersetCard,Ico,min',max',exists_min_image}`, `Fintype.card_subtype_compl`, `Nat.{even_or_odd,findGreatest,find}`, `LocallyFiniteOrder ℕ` (`Mathlib.Order.Interval.Finset.Nat`), and `Mathlib.Data.Fintype.Sum`. Only a handful of line numbers in §5.1 are slightly stale (`MINOR-2`).

---

## Part 5. Consolidated Findings (`BLOCKING` / `MAJOR` / `MINOR`) and Exact Fixes

### BLOCKING Findings
- **None (`0`).** The core mathematical proof (Woodall 1972 Thm 4 via W1–W7, Wall 1 CPW, Wall 2 `NO-3T` + Staircase, Stability/Uniqueness at `f(k) + 1`, Zero-Woodall $k = 4$) and the Lean 4 `module` + `--setup` architecture are fundamentally sound.

### MAJOR Findings (`6` — All Must Be Applied as Errata / Pre-Build Fixes)

1. **`MAJOR-1` (Math — False SOS Identities in Lemma 7.4 Regimes I & II, [PROOF_R1.md L775, L779, L791](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L774-L792)):**
   - **Issue:** Both Regime I ($3 \le k \le 8$, line 775) and Regime II ($k = 9$, line 791) double-count $2 s_D s_J$, giving SymPy residual `-2 * s_D * s_J` (equality is false whenever $s_D > 0, s_J > 0$).
   - **Exact Fix:**
     - Line 775: replace `+ s_J(2d + 2s_D + 6)` by `+ s_J(2d + 6)` (exact residual `0`, still `≥ 8 > 0`); update the parenthetical term breakdown on line 779 accordingly.
     - Line 791: replace `+ 2 s_J(d + s_D)` by `+ 2 d s_J` (exact residual `0`, still `≥ 2 > 0`).
     - Ensure `KGLow.Staircase_Arith` (`#5`) encodes the corrected identities.

2. **`MAJOR-2` (Math + Plan — Uncovered $T = 3$ Case in Zero-Woodall $k = 4$, [PROOF_R1.md L886, L935–L937, L956–L961](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L886-L961) & [PLAN_KGL.md `#14 K4_KST_N15`](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L331)):**
   - **Issue:** Section 9 claims Wall 2 + Strict-Deficit cover $T \in \{0, 1, 2, 3\}$ at $k = 4$, while Corollary 9.3 only discharges $T \in \{4, 5, 6, 7\}$ (claiming slack `- 2`). In reality, Sections 1.3, 7.1 (Lemma 7.1), 7.2, and `PLAN_KGL.md` E6 (`Staircase_Refute`) only cover $0 \le T \le k - 2 = 2$, leaving **$T = 3$ ($|U| \le 4$)** uncovered!
   - **Exact Fix:** Extend Corollary 9.3(2) (`largeT_k4_bound_slack` in `KGLow.K4_KST_N15`) to **$T \in \{3, 4, 5, 6, 7\}$** with exact inequality $|U|\Delta + h_{K4}(T) + T(\Delta - 14) \le 7(\Delta - 3)$ (dropping `- 2`, since at $T = 3, |U| \le 4$: $4\Delta + 21 + 3(\Delta - 14) = 7(\Delta - 3)$ with zero Woodall/KST needed, and $T(\Delta - 14) \ge 3(\Delta - 14) > \Delta - 14$ still yields stability at $\Delta \ge 15$). Update line 886 to Wall 1 ($T \in \{3, 4, 5, 6, 7\}$) and Wall 2 ($T \in \{0, 1, 2\}$).

3. **`MAJOR-3` (Math — Off-by-One Cycle-Splicing Bug at $i = 2$ in Lemma 9.2 Case 5, [PROOF_R1.md L928–L929](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L927-L930)):**
   - **Issue:** Line 929 claims that for $2 \le i \le p - 1$, $(u_1, u_i, \dots, u_p, u_{i-1}, \dots, u_2)$ is a simple $p$-cycle; at $i = 2$ (the sole case when $p = 3$), $u_{i-1} = u_1$, repeating $u_1$ with an inverted segment.
   - **Exact Fix:** Merge $i = 2$ with $i = p$: if $i = 2$ or $i = p$, then $u_1 u_p \in E_J$ directly, so $(u_1, u_2, \dots, u_p)$ is a simple $p$-cycle; restrict the spliced cycle $(u_1, u_i, \dots, u_p, u_{i-1}, \dots, u_2)$ to $3 \le i \le p - 1$ (forcing $p \ge 4$). Implement this corrected split in `KGLow.K4_P7Free` (`#13`).

4. **`MAJOR-4` (Lean Plan — Universe Polymorphism Trap in `KGLow.WoodallThm4Prop`, [PLAN_KGL.md L176–L180](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L176-L180)):**
   - **Issue:** `def KGLow.WoodallThm4Prop (k : ℕ) : Prop := ∀ {W : Type*} ...` creates a hidden universe parameter `WoodallThm4Prop.{u}`, causing elaboration failures in `#10–#12, #15` unless `{V : Type u}` and `WoodallThm4Prop.{u} k` share `u` explicitly.
   - **Exact Fix:** Define `WoodallThm4Prop (k : ℕ) : Prop` on `Fin n` (`∀ {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], 4 * k - 3 ≤ n → ...`, living purely in `Type 0`, transported via `Fintype.equivFin` inside `CliquePaddedWoodall`) while keeping `woodall_thm4_cycles` and `woodall_thm4_c2kfree` polymorphic in `{W : Type*}` — OR explicitly thread `universe u` (`WoodallThm4Prop.{u} k` + `{V : Type u}`) across `#10–#12, #15`.

5. **`MAJOR-5` (Lean Plan — Hard `≤ 395`-LOC Cap Overflow on `#18 StabilityUnique` & Tightness on `#17 Sanity_HairyK`, [PLAN_KGL.md L260–L262, L334–L335](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L258-L336)):**
   - **Issue:** Frozen `KGen/StabilityUnique.lean` is already `369` LOC (`26` lines below `395`), so adding `c2kfree_strongClique_stability`, `c2kfree_strongClique_unique_4k_sub_1`, and `c8free_strongClique_unique_d15` pushes `#18` to `~420–435` LOC (violating Gate V3). Frozen `KGen/Sanity_HairyK.lean` is `346` LOC, so 3 extra 12-line boundary witnesses push `#17` to `~382–390` LOC.
   - **Exact Fix:** Pre-split `#18` into `KGLow.StabilityUnique_Iso` (`~200` LOC: `hairyKDelta_adj_iff'`, `iso_hairyKDelta_of_structure` with `2 * k - 1 ≤ Δ`, `extremal_structure_of_stability`) + `KGLow.StabilityUnique` (`~180` LOC: all four public stability/uniqueness headlines), making `19` modules total; and factor a shared `private lemma boundary_witness` in `KGLow.Sanity_HairyK` so all 5 concrete boundary theorems are 2-line calls (`~345` LOC).

6. **`MAJOR-6` (Lean Plan + Proof — Private `KGen.UnifiedAccounting.card_filter_U'_add_inducedEdges_le`, [PROOF_R1.md L449](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L449) & [PLAN_KGL.md `#10, #11, #14`](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L327-L331)):**
   - **Issue:** `card_filter_U'_add_inducedEdges_le` is `private` in frozen `KGen/UnifiedAccounting.lean:56`, and public `card_edgeFinset_le_of_decomp` hardcodes `T * (2 * T + 1)`. Neither `LargeT_CPW` nor `K4_KST_N15` can invoke it directly.
   - **Exact Fix:** Add a public ~35-line lemma `card_edgeFinset_add_inducedEdges_le_delGraph` (`C.card + (inducedEdges G U).card ≤ U.card * Δ + (delGraph (edgeInducedGraph G C hC) U).edgeFinset.card`) in `KGLow.No3T_Accounting` (`#7`), and add `public import KGLow.No3T_Accounting` to `KGLow.CliquePaddedWoodall` (`#10`, `+0.0 MiB` disk; `#14 K4_KST_N15` already imports `No3T_Accounting` transitively via `Staircase_Refute`).

### MINOR Findings (`5`)

1. **`MINOR-1` (Lean Simplification in Lemma W4, [PROOF_R1.md L240](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L240)):** In the $|S_1| = |S_2| = 1$ boundary case of Lemma W4 (with $p \ge 3$), use connectedness of $F - v_1$ to connect $v_0$ to $v_2$ outside $v_1$ and close with $v_0 - v_1 - v_2$, avoiding any edge-deletion graph $F - v_0 v_1$ in `Woodall_Vine`.
2. **`MINOR-2` (Stale Mathlib Line Numbers in [PLAN_KGL.md §5.1](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L344-L350)):** Update line references for pinned Mathlib `0df444a3`: `Walk.IsPath` = `L74`, `Walk.IsCycle` = `L84` (not `L39`); `SimpleGraph.neighborFinset` = `L168` (not `L21`); `SimpleGraph.sum_degrees_eq_twice_card_edges` = `L102` (not `L22`); `Finset.powersetCard` = `L198` (not `L193`); `Finset.mem_powersetCard` = `L202` (not `L199`). All names and transitive closures are valid.
3. **`MINOR-3` (Build-Script Guardrails & Tier-C Count in [PLAN_KGL.md §2.1, §6.1](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L213-L236)):** Tier-C transitive module count is `2,716–2,727` (including the `13–21` `KGen.*` modules), disk size `787.6–787.9 MiB`. Explicitly specify `-R /workspace/research/STRC6/kgen/src` when building the `21` frozen `KGen` `.olean`s into `/tmp/KGLOW/kgen_olean/`, and update `DEFAULT_PROGRESS_MD` from `kgen/BUILD_PROGRESS.md` to `kglow/BUILD_PROGRESS.md` when copying `kgen/tools/lean_build.py` so frozen `STRC6/kgen/` is never touched.
4. **`MINOR-4` (`Woodall_Vine` Anon-RSS Headroom, [PLAN_KGL.md §4.2 `#3`](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L320)):** Given `625–638 MiB` `RssFile` and heavy list-splicing/interval proofs (cf. `KGen.CycleInterp_Main` at `219.8 MiB` Anon and `SmallD_Bounds` at `267.2 MiB` Anon), `Woodall_Vine` may reach `~850–920 MiB` rather than `800–885 MiB`; keep the pre-planned F1 split (`Woodall_VineCore` + `Woodall_VineGlue`) ready at Gate 0A-2's `950 MiB` trigger.
5. **`MINOR-5` (Documentation Clarity in [PROOF_R1.md §2.1](file:///workspace/research/STRC6/kglow/PROOF_R1.md#L100-L109) & [PLAN_KGL.md §1.4](file:///workspace/research/STRC6/kglow/PLAN_KGL.md#L169)):** Note that Woodall's $\ell \le \lfloor (n+3)/2 \rfloor$ is sharp for odd $n$ (even $n$ admits $\lceil (n+3)/2 \rceil$ via Kopylov, unneeded here), and write out the explicit signature of `c8free_strongClique_stability_d15` (`6 * Δ - 6 ≤ C.card` for `15 ≤ Δ`) in `PLAN_KGL.md` §1.4.

---

Verdict: READY-AFTER-FIXES
