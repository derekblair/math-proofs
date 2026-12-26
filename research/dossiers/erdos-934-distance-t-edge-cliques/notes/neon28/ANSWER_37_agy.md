# ANSWER 37

---

## Task A: Soundness Review of the Round-37 IP Certificate Verifier

### Executive Summary of Verdicts

| # | Item | Verdict | Exact Lines & Key Finding |
|---|---|---|---|
| **1** | Rows `R1`–`R8`, anchors, edge-pair rule in `vmodel37.py` | **SOUND on `profiles37.json`; conditional / minor GAPS in general API** | `R1, R2, R4, R7, R8z, R8a, R8c`, edge-pair rule (L44–45) are **SOUND** per root. **GAPS** in general `vmodel37.py` (none triggered on `profiles37.json`, where `cp3 = 0, lam2 = 0, cp2 <= 2`, and `E` keys are sorted): L39 (`md >= 2` forces all `cp2` anchors; wrong if `cp2 >= 3` or `cp3 > 0`), L58 (`R3` omits `2*lam3` if `cp3 > 0` and assumes `lam2` is half-edge incidence and `p(y) <= 3`), L71–73 (`R6` uses `4 - nm2` without guarding `lam2 == 0` and `cp3 == 0`), L33 (`E` keys not canonicalized with `sorted(a)`). Also note `FMAX = 3` (L21, L25) is an external hypothesis (from R8.2(3) at $u_i$), though vacuous on `profiles37.json` because every listed type satisfies $w - k + 1 \le 3$. |
| **2** | Finite upper bounds `ub` in `model()` implied by rows + nonnegativity? | **GAP (comment false for `l[i]`; combinatorially valid)** | L93 (`n`), L94–95 (`e`), L97 (`z`) are **SOUND** (implied by `R1`, `R4+R1`, `R8z` + nonnegativity). **GAP at L89 & L96:** `l[i] <= cp2 + 2*cp3 + ee` is **NOT** implied by `R1`–`R8` + nonnegativity (which only imply `l[i] <= 2*cp2 + 6*cp3 + 2*ee + lam2` via `R3`). It *is* a valid per-root combinatorial bound (girth $\ge 6$ + $p(y) \le 3$), so it loses no real root, but it adds information not present in `R1`–`R8`. |
| **3** | `verify37.leaf_ok` Farkas test (rounding & sign handling) | **SOUND** (given integer `L, U`) | L13–31: exact `Fraction` arithmetic, correct sign handling (`hi is None` rejected for `w > 0`, `lo is None` rejected for `w < 0`), valid box lower bound `Lm`, exact integer rounding via `Fraction.__floor__` (`math.floor(Ub)`) when all `cj.denominator == 1`. (Degrades to floats if `walk` lets non-integer `s` enter `L, U` — see Q4/Q5.) |
| **4** | Tree coverage & anchor $S_6$ reduction | **GAP in tree coverage (`walk`); SOUND for $S_6$ reduction** | **CRITICAL GAP in `verify37.py` L40–41:** `walk` never checks `type(s) is int` (nor `0 <= j < len(L)`). A non-integer `s` drops integer points (e.g. `s = 0.5` drops `x_j = 1`) and allows a 2-node, 0-leaf tree to certify *any* feasible model as empty! With `type(s) is int` enforced, binary integer split + empty-box pruning is **SOUND**. Anchor $S_6$ equivariance (`vmodel37.py` L99–107, `verify37.py` L44–53) is **SOUND**. |
| **5** | Solver independence & prover-fooling attacks | **SOUND on imports; GAPS (exploitable) in `verify37.py`** | Imports (`sys, json, gzip, os, math, fractions, vmodel37`) are completely independent of HiGHS/CP-SAT/scipy/numpy (**SOUND**). **CRITICAL GAPS** a malicious prover can exploit: (i) non-integer `s` at L40–41 (universal 2-node spoof); (ii) silent skip of missing certificate files at L59 (`if not os.path.exists(f): continue`) + zero exit status on failure (L61–64); (iii) CLI/doc group mismatch (`margin-none` at L2 vs `ip`, `ip_margin`, `margin` in `profiles37.json`). |
| **6** | Trusted base (`profiles37.json` & upstream) | Explicit TCB enumerated below | Enumeration completeness (276,472 profiles), Stage-1/2 pruning and hand theorems, pickle-to-JSON export, upstream assumptions (6-regular girth-6 $n=433$, $N_5 = \emptyset$, $p_3 \le 3$), and full coverage across all three JSON groups. |

---

### Detailed Answers to Questions 1–6

#### Question 1: Are `R1`–`R8`, anchor rules, and the edge-pair rule in `vmodel37.py` valid per-root necessary conditions?

Context: a root $v$ of a $6$-regular, girth-$6$ graph $G = H$ at $n = 433$ ($\delta = 12$), with $N_5(v) = \emptyset$, $N_4$-types $(k, m, w, \text{mode})$, clique rule $S(x) \cup S(x') = [6]$, and $f_x(i) \le 3$. All checks below are strictly per root (no averaging).

- **Class domain & `FMAX = 3` (`vmodel37.py` L21, L22–27): SOUND (under stated context).**
  - For $x \in N_4(v)$ and branch $i \in S(x)$, $f_x(i) \ge 1$ counts length-$3$ geodesics $u_i - y - z - x$. By girth $6$, two such paths cannot share $y$ or $z$, so $f_x(i) = p_3^{(u_i)}(x)$.
  - Note: $f_x(i) \le 3$ does *not* follow from girth $6$ at $v$ alone; it uses Theorem R8.2(3) at the neighbor root $u_i$ ($\delta = 12 \le 14 \implies p_3^{(u_i)}(x) \le 3$), which is given in the problem context.
  - Moreover, on every profile in `profiles37.json` (across all three groups `"ip"`, `"ip_margin"`, `"margin"`), every listed type $(k, m, w, \text{mode})$ satisfies $w - k + 1 \le 3$, so since $f_x(i) \ge 1$ on $S(x)$ ($|S(x)| = k$), $\max_i f_x(i) \le w - k + 1 \le 3$ holds automatically anyway.

- **Anchor rules (`vmodel37.py` L35–42): SOUND on `profiles37.json`; GAP in general (`L39`).**
  - When $cp_3 = 0$, every $p = 2$ vertex $y_a \in N_3(v)$ ($a \in \{0, \dots, cp_2 - 1\}$) has two parents in distinct branches (two parents in the same branch would create a $C_4$ with $u_i$), defining an anchor pair $A_a \in Q = \binom{B}{2}$.
  - If $x \in N_4(v)$ is adjacent to $y_a$, then $x$ has a length-$3$ geodesic to $u_i$ through $y_a$ for both $i \in A_a$, hence $A_a \subseteq S(x)$. This justifies L42 (`all(set(anc[a]) <= set(S) for a in an)`). Note that when $cp_2 = 2$ and $A_0 = A_1$, a `md = 2` vertex actually satisfies $f_x(i) \ge 2$ on $A_0$, which `vmodel37.py` does not impose — leaving it as a sound relaxation.
  - **GAP at L39 (`else: opts=[tuple(range(cp2))]`):**
    1. If $cp_2 \ge 3$ and `md == 2`, a vertex adjacent to $2$ of the $cp_2$ anchors should have `opts = list(itertools.combinations(range(cp2), 2))`, not `[tuple(range(cp2))]` (which forces attachment to all $cp_2$ anchors). (At $\delta = 12$, $cp_2 \le 2$ is forced by $4.5 \times 3 = 13.5 > 12$, but `vmodel37.py` never asserts `cp2 <= 2`.)
    2. If $cp_3 > 0$, `vmodel37.py` has no anchors for $p = 3$ vertices at all, and any `md >= 2` type representing attachment to a $p = 3$ vertex is mishandled by `tuple(range(cp2))`.
  - On `profiles37.json`: every profile has `cp3 = 0` and `cp2 in {0, 1, 2}`, and `md == 2` occurs only in the two `cp2 = 2` profiles, so L39 is **SOUND on `profiles37.json`**, but should guard `assert cp3 == 0 and cp2 <= 2` (and `md in (0, 1, 2)`).

- **Edge-pair rule (`vmodel37.py` L44–45): SOUND.**
  - `set(cls[i][2]) | set(cls[j][2]) == set(B)`: for any $xx' \in E(N_4(v))$ and every $i \in B$, the $L(G)^4$-clique condition with $vu_i$ requires $\min(d(x, \{v, u_i\}), d(x', \{v, u_i\})) \le 3$; since $d(x, v) = d(x', v) = 4$, this is $i \in S(x) \cup S(x')$.
  - `not set(cls[i][4]) & set(cls[j][4])`: if $a \in \text{an}(x) \cap \text{an}(x')$, both $x$ and $x'$ are adjacent to $y_a \in N_3(v)$, so an edge $xx'$ creates a triangle $y_a - x - x' - y_a$, contradicting girth $6$. (This also correctly excludes $i = j$ whenever `an` is nonempty.)

- **Row `R1` (`vmodel37.py` L56): SOUND.**
  - Partitioning vertices of each type $t$ by `(S, f, an)` is exact (subject to `FMAX = 3` and the anchor-set encoding above).

- **Row `R2` (`vmodel37.py` L57): SOUND.**
  - Fix branch $i \in B$. By $6$-regularity and girth $6$, $u_i$ has $5$ children in $N_2^{(i)}$, each of which has $5$ children in $N_3(v)$. Two distinct vertices in $N_2^{(i)}$ cannot share a child in $N_3(v)$ (else a $C_4$ with $u_i$), so $N_3^{(i)} := N(N_2^{(i)}) \cap N_3(v)$ has exact size $25$, and every $y \in N_3^{(i)}$ has exactly one parent in $N_2^{(i)}$.
  - Each $y \in N_3^{(i)}$ has degree $6$, $p(y)$ neighbors in $N_2(v)$, and $\text{lat}(y) := |N(y) \cap N_3(v)|$ lateral neighbors, hence $6 - p(y) - \text{lat}(y) = 5 - (p(y) - 1 + \text{lat}(y))$ neighbors in $N_4(v)$.
  - Summing over $y \in N_3^{(i)}$ gives $\sum_{x \in N_4(v)} f_x(i) + l_i = 125$, where
    $$l_i := \sum_{y \in N_3^{(i)}} \big(p(y) - 1 + \text{lat}(y)\big) \in \mathbb{Z}_{\ge 0}.$$
  - This matches L57 identically.

- **Row `R3` (`vmodel37.py` L58–59) and per-branch bound `0 <= l_i <= cp2 + 2*cp3 + e` (`vmodel37.py` L96): SOUND on `profiles37.json`; minor GAP in general (`L58`).**
  - By girth $6$, a vertex $y \in N_3(v)$ has its $p(y)$ parents in $p(y)$ *distinct* branches, so $y$ belongs to exactly $p(y)$ sets $N_3^{(i)}$. Summing $l_i$ over $i \in B$ yields the exact identity
    $$\sum_{i=0}^5 l_i = \sum_{y \in N_3(v)} p(y)(p(y) - 1) + \sum_{y \in N_3(v)} p(y)\,\text{lat}(y) = 2\,cp_2 + 6\,cp_3 + 2e + \lambda_2 + 2\lambda_3 + \sum_{p(y) \ge 4} \big(p(y)(p(y)-1) + (p(y)-1)\,\text{lat}(y)\big),$$
    where $e = |E(N_3(v))|$ and $\lambda_r := \sum_{y : p(y) = r} \text{lat}(y)$ (half-edge incidences).
  - **Minor GAP at L58:** `Ls = 2*cp2 + 6*cp3 + 2*ee + lam2` implicitly assumes (a) $p(y) \le 3$ (from R8.2(3) at $\delta \le 14$), (b) $\lambda_3 = 0$ (which holds at $\delta = 12$ because $cp_3 \ge 1, e \ge 1$ costs $\ge 11.25 + 2 = 13.25 > 12$ in $L_3^{(5/8)}$), and (c) `lam2` counts half-edge incidences rather than edges touching a $p = 2$ vertex (distinction only matters if a lateral edge joins two $p = 2$ vertices, which also costs $\ge 13.25 > 12$). On `profiles37.json`, `cp3 = 0` and `lam2 = 0` everywhere, so L58–59 is exact there.
  - **Per-branch upper bound $0 \le l_i \le cp_2 + 2\,cp_3 + e$ (L96): SOUND per root (under girth $\ge 6$ and $p(y) \le 3$).**
    - $\sum_{y \in N_3^{(i)}} (p(y) - 1) \le \sum_{y \in N_3(v)} (p(y) - 1) = cp_2 + 2\,cp_3$ (for $p(y) \le 3$).
    - No lateral edge $yy' \in E(N_3(v))$ can have both endpoints in the same branch $N_3^{(i)}$: if their parents $z, z' \in N_2^{(i)}$ coincide, $z - y - y' - z$ is a $C_3$; if $z \neq z'$, $u_i - z - y - y' - z' - u_i$ is a $C_5$, both forbidden by girth $6$. Hence $\sum_{y \in N_3^{(i)}} \text{lat}(y) \le e$.
    - Adding the two bounds gives $0 \le l_i \le cp_2 + 2\,cp_3 + e$.

- **Row `R4` (`vmodel37.py` L60–64): SOUND.**
  - Every $x \in N_4(v)$ of class $c$ has degree $6$, $m_c$ neighbors in $N_3(v)$, $0$ neighbors in $N_{\le 2}(v)$ (by distance $4$), and $0$ neighbors in $N_5(v)$ (since $N_5(v) = \emptyset$), hence exactly $6 - m_c$ neighbors in $N_4(v)$. Counting endpoints of edges inside $N_4(v)$ (factor $2$ on $i = j$, factor $1$ on $i \neq j$) gives $(6 - m_c) n_c = \sum_{\text{inc}[c]} v e$.

- **Row `R5` (`vmodel37.py` L65–70): SOUND on `profiles37.json`; minor defensive GAP at L33.**
  - Summing `e[i, j]` grouped by `tuple(sorted((k_i, k_j)))` equals the profile's edge-class count `E[key]` (or $0$ if absent). When `c > 0` for a `(k, k')` with no valid class pair in `pairs`, L70 emits the explicit unsatisfiable row `0 = c` (`co = {}, lo = c, hi = c`), which `verify37.leaf_ok` certifies cleanly (e.g. with `w = -1`, giving `Ub = -c < 0 = Lm`).
  - **Minor defensive GAP at L33:** `E = {tuple(a): b for a, b in p['E']}` does not sort `a`. If an input profile contained an unsorted pair `[4, 2]`, L68 would read `E.get((2, 4), 0) == 0` while L70 would skip `(4, 2)` because `(2, 4) in kk`. All keys in `profiles37.json` are already sorted (`k1 <= k2`), so this is not triggered, but L33 should be `tuple(sorted(a))`.

- **Row `R6` (`vmodel37.py` L71–73): GAP in general `vmodel37.py`; SOUND on `profiles37.json`.**
  - **GAP at L71–73:** When `cp2 == 2`, each $p = 2$ vertex $y_a \in N_3(v)$ has $4 - \text{lat}(y_a)$ neighbors in $N_4(v)$, so the number of `md == 1` vertices anchored at $a$ is $4 - \text{lat}(y_a) - n_{\text{mode}2}$ (assuming $cp_3 = 0$), **not** $4 - n_{\text{mode}2}$.
  - Unlike `gen27.py` L7 (which explicitly notes `lam2 = 0`), `vmodel37.py` L71 checks only `if cp2 == 2:` without checking `lam2 == 0` and `cp3 == 0`.
  - At $\delta = 12$, `cp2 == 2` forces `cp3 = 0` and `lam2 = 0` (since a lateral edge at a $p = 2$ vertex with $cp_2 = 2$ costs $\ge 9 + 1 + \frac{17}{8} = 12.125 > 12$), and both `cp2 == 2` profiles in `profiles37.json` have `cp3 = 0, e = 0, lam2 = 0`. Thus L71–73 is **SOUND on `profiles37.json`**, but missing a mandatory guard in general.

- **Row `R7` (`vmodel37.py` L74–81): SOUND.**
  - Fix anchor $a \in \{0, \dots, cp_2 - 1\}$ and class $c$. `At` is the set of all classes anchored at $a$.
  - If $c \in At$, then `a in cls[c][4] & cls[c2][4]` for every $c_2 \in At$, so no pair `(c, c2)` exists in `pairs` (L45), `co` is empty, and no row is added. (Thus the `2 if c == c2 else 1` branch on L80 is unreachable dead code, which is harmless.)
  - If $c \notin At$, then every $x$ of class $c$ is non-adjacent to $y_a$. If $x$ had $\ge 2$ neighbors in $N(y_a) \cap N_4(v) = \bigcup_{c_2 \in At} V(c_2)$, they would form a $C_4$ with $y_a$ and $x$, violating girth $6$. Hence every $x$ of class $c$ has at most $1$ neighbor in $\bigcup_{c_2 \in At} V(c_2)$; summing over $V(c)$ gives $\sum_{c_2 \in At} e_{c, c_2} \le n_c$.

- **Rows `R8z`, `R8a`, `R8c` (`vmodel37.py` L82–88): SOUND.**
  - Since $a_q := \sum_{c \in V_2(q)} n_c \in \{0, 1, \dots, n_2\}$ with $n_2 = \sum_{t : k=2} \text{count}(t)$ (L47), setting $z_{q, a_q} = 1$ and $z_{q, t} = 0$ ($t \neq a_q$) satisfies `R8z` (L85) and `R8a` (L86) with $z \in \{0, 1\}$.
  - For `R8c` (L88): $V_2(q)$ and $V_4(\bar q)$ are disjoint, so `es` (L87) enumerates each edge variable between them once. Let $H_q$ be the induced bipartite graph between $V_2(q)$ (size $a = a_q$) and $V_4(\bar q)$ (size $b = \sum_{j \in V_4} n_j$). By girth $6$, $H_q$ is $C_4$-free, so the neighbor-pairs $\binom{N_{H_q}(u)}{2}$ for $u \in V_4(\bar q)$ are pairwise disjoint subsets of $\binom{V_2(q)}{2}$, giving $\sum_{u \in V_4(\bar q)} \binom{d_u}{2} \le \binom{a}{2}$.
  - For **every** integer $d \ge 0$ (including $d \ge 3$, which can arise for types like `(4, 2, 4, 2)` or `(4, 3, 4, 1)`), we have $d \le 1 + \binom{d}{2}$ (since $1 + \frac{d(d-1)}{2} - d = \frac{(d-1)(d-2)}{2} \ge 0$ for $d \ge 1$, and $0 \le 1$ for $d = 0$).
  - Summing over $u \in V_4(\bar q)$ gives
    $$|E(H_q)| = \sum_{u \in V_4(\bar q)} d_u \le b + \sum_{u \in V_4(\bar q)} \binom{d_u}{2} \le b + \binom{a}{2} = \sum_{j \in V_4} n_j + \sum_{t=0}^{n_2} \binom{t}{2} z_{q, t},$$
    matching L88 exactly.

---

#### Question 2: Are the finite upper bounds in `model()` implied by the rows and nonnegativity?

- **Verdict: GAP (at `vmodel37.py` L89 and L96).**
  - `n[ci] <= cnt[ti]` (L93): **SOUND** — directly implied by `R1` (L56) and $n \ge 0$.
  - `e[i, j] <= min((6 - m_i)*cnt_i, (6 - m_j)*cnt_j)` (L94–95): **SOUND** — implied by `R4` (L64), `R1` (L56), $e \ge 0$, and $6 - m_c \ge 0$ (since for $i = j$, $2 e_{i,i} \le (6 - m_i) n_i \le (6 - m_i)\,\text{cnt}_i$, so dividing by $1$ is a valid, slightly looser bound).
  - `z[qi, t] <= 1` (L97): **SOUND** — directly implied by `R8z` (L85) and $z \ge 0$.
  - **`l[i] <= cp2 + 2*cp3 + ee` (L96): GAP relative to the claim on L89 ("each implied by the rows and nonnegativity").**
    - From `R1`–`R8` and nonnegativity alone, `R3` (L59) only implies $l_i \le 2\,cp_2 + 6\,cp_3 + 2e + \lambda_2$ (and `R2` only gives $l_i \le 125$).
    - Whenever $cp_2 + cp_3 + e > 0$ (which occurs in the $e \ge 1$ and $cp_2 \ge 1$ profiles of `profiles37.json`), `cp2 + 2*cp3 + ee < 2*cp2 + 6*cp3 + 2*ee + lam2`, so L96 imposes a **strictly stronger** constraint than `R1`–`R8` + nonnegativity.
    - As proved in Question 1, $l_i \le cp_2 + 2\,cp_3 + e$ **is** a valid per-root combinatorial bound (girth $\ge 6$ + $p(y) \le 3$), so adding it does not lose any real root. However, the comment on L89 is inaccurate; for clarity and self-containment, either emit `R3b: l[i] <= cp2 + 2*cp3 + ee` as an explicit row (matching `R1`–`R8`), or fix the comment on L89 to flag L96 as an independent girth-$6$ constraint.

---

#### Question 3: Is `verify37.leaf_ok` a correct Farkas test (including integer rounding and sign handling)?

- **Verdict: SOUND** (`verify37.py` L13–31), assuming `L` and `U` are exact integer vectors (see Q4/Q5 for the float-leakage bug in `walk`).
  - **Row multipliers & sign handling (L15–24):** Each row `(name, co, lo, hi)` encodes $lo_r \le A_r x \le hi_r$ (`lo is None` means $-\infty$, i.e. a `<=` row; `hi is None` means $+\infty$, i.e. a `>=` row).
    - For $w > 0$: L19 rejects if `hi is None`, else adds $w \cdot hi_r$ to `Ub`. Valid because $w A_r x \le w hi_r$.
    - For $w < 0$: L22 rejects if `lo is None` (so negative multipliers on `<=` rows are properly rejected!), else adds $w \cdot lo_r$ to `Ub`. Valid because multiplying $lo_r \le A_r x$ by $w < 0$ gives $w A_r x \le w lo_r$.
    - For $w = 0$: L17 skips.
    - Summing over all $r \in y$ gives $c \cdot x \le Ub$ for every feasible $x$, with exact `Fraction` arithmetic (since `w` is a `Fraction` and every row entry `a`, `lo`, `hi` from `vmodel37.py` is a Python `int`).
  - **Box lower bound (L25–28):** For any $x \in \prod_j [L_j, U_j]$, $c_j x_j \ge c_j L_j$ if $c_j > 0$ and $c_j x_j \ge c_j U_j$ if $c_j < 0$. Hence $c \cdot x \ge Lm$.
  - **LP infeasibility test (L29):** If $Lm > Ub$, no real $x \in [L, U]$ satisfies the rows.
  - **Integer-rounding test (L30):**
    - Every entry `c[j]` is a `Fraction` (because L24 adds `w * a` where `w` is a `Fraction` and `a != 0` is an `int`; even if terms cancel to zero, `c[j]` remains `Fraction(0, 1)` with `.denominator == 1`).
    - Thus `all(cj.denominator == 1 for cj in c.values())` certifies $c \in \mathbb{Z}^n$.
    - For any integer feasible point $x \in \mathbb{Z}^n \cap [L, U]$, $c \cdot x \in \mathbb{Z}$ and $c \cdot x \le Ub \implies c \cdot x \le \lfloor Ub \rfloor$.
    - In Python 3, `math.floor(Ub)` invokes `Fraction.__floor__`, which performs exact integer division `Ub.numerator // Ub.denominator` (no floating-point conversion). Hence `Lm > math.floor(Ub)` rigorously proves no integer feasible point exists in $[L, U]$.
  - **Edge case (`c == {}`):** Handled cleanly (e.g. an empty unsatisfiable `R5` row `0 = c` with `c > 0` and `w = -1` yields `c = {}`, `Lm = 0 > -c = Ub`, returning `True`).

---

#### Question 4: Is tree coverage complete, and is the anchor $S_6$ reduction sound?

- **Part 4a — Tree coverage (`verify37.py` L32–43): GAP (CRITICAL) at L40–41.**
  - **Mathematical logic (assuming integer `s` and valid `j`):** For any integer $x_j \in [L_j, U_j]$ and any integer $s \in \mathbb{Z}$, either $x_j \le s$ (so $x_j \in [L_j, \min(U_j, s)]$) or $x_j \ge s + 1$ (so $x_j \in [\max(L_j, s + 1), U_j]$). Any box with $L_k > U_k$ for some $k$ is genuinely empty (L36). Since the JSON tree is finite, reaching empty boxes or `leaf_ok` leaves on all paths covers the entire root box $[0, ub] \cap \mathbb{Z}^{nv}$.
  - **CRITICAL GAP at L40–41:** `walk` never checks `type(s) is int` (or `type(j) is int and 0 <= j < len(L)`).
    - If `s` is a non-integer float (e.g. `s = 0.5`), the split produces $x_j \le 0.5$ and $x_j \ge 1.5$, **dropping the integer $x_j = 1$**, and also injects floats into `L`/`U` (which silently degrades `Fraction * float -> float` in `leaf_ok` L27–28).
    - Worse, a 2-node tree with **zero leaves** certifies *any* model with a $[0, 1]$ variable as infeasible (see Q5 Exploit #1 below).
    - (Honest certificates from `prove37.py` L55 always use `s = int(np.floor(x[j]))`, so this does not invalidate honestly generated certificates, but it is a soundness hole in the standalone verifier.)

- **Part 4b — Anchor $S_6$ reduction (`vmodel37.py` L99–107; `verify37.py` L44–53): SOUND.**
  - **Equivariance of `model(p, anc)` under $S_6$:** Let $\pi \in S_6$ act on $B = \{0, \dots, 5\}$. `img(anc, pm)` (L102) maps each anchor pair $A_a = \{x, y\}$ to $\{\pi(x), \pi(y)\}$ while keeping the anchor index $a \in \{0, \dots, cp_2 - 1\}$ fixed.
    - Classes map bijectively via $(ti, t, S, f, \text{an}) \mapsto (ti, t, \pi(S), f^\pi, \text{an})$ with $f^\pi_{\pi(i)} = f_i$: support size $k$, weight sum $w$, bound $f \le \text{FMAX}$, and anchor containment $A_a \subseteq S \iff \pi(A_a) \subseteq \pi(S)$ are all preserved.
    - Edge pairs (`pairs`, L44–45) map bijectively because $S \cup S' = B \iff \pi(S) \cup \pi(S') = B$ and $\text{an} \cap \text{an}' = \emptyset$ is unchanged.
    - Variables `l[i] -> l[pi(i)]` and `z[q, t] -> z[pi(q), t]` map bijectively.
    - Checking every constraint row and bound: `R1` (type $ti$ invariant), `R2` (branch $i \mapsto \pi(i)$ with identical coefficient $f_c(i) = f^\pi_{\pi(c)}(\pi(i))$ and `l[i] -> l[pi(i)]`), `R3` (symmetric sum over $B$), `R4` (degree $6 - m_c$ and incident edges preserved, including loops), `R5` (support sizes $k$ invariant), `R6` (anchor index $a$ and `md == 1` preserved), `R7` (anchor index $a$ and `At` preserved), `R8z/R8a/R8c` ($q \mapsto \pi(q)$ and $B \setminus q \mapsto B \setminus \pi(q)$ preserve $V_2(q), V_4(\bar q)$ and their edges), and `ub` (all four cases depend only on type/profile scalars) are all strictly equivariant under $\pi$.
    - Therefore, `model(p, anc)` is integer-feasible iff `model(p, img(anc, pm))` is integer-feasible.
  - **Exhaustive coverage (`vmodel37.py` L104–107; `verify37.py` L45–52):** `itertools.product(Q, repeat=cp2)` enumerates all $15^{cp_2}$ ordered anchor tuples (including repeated pairs $A_0 = A_1$, which are legal in girth $6$, and `[()]` when $cp_2 = 0$). `cover[anc]` records an explicit permutation `pm` mapping `anc` to its canonical rep `best[0]`, and `check_profile` verifies that every one of the $15^{cp_2}$ tuples maps to a rep present in `cert` (L47–48) and that every rep's tree passes `walk` (L49–52). **SOUND.**

---

#### Question 5: Is the verifier independent of the solver? Anything a prover could do to fool it?

- **Solver independence (`verify37.py` L10–12; `vmodel37.py` L20): SOUND.**
  - `verify37.py` imports only `sys, json, gzip, os, math, fractions.Fraction` and `vmodel37.{model, anchor_reps}`. `vmodel37.py` imports only `itertools`. Neither touches `scipy`, `numpy`, `highs`, `ortools`, `gen27`, or `prove37`.

- **Ways a malicious prover could fool `verify37.py`: GAPS (2 critical exploits + 2 operational/validation issues).**
  1. **CRITICAL EXPLOIT #1 — Universal 2-node spoof via non-integer `s` (`verify37.py` L40–41):**
     Pick any variable index $j$ with initial bounds $[0, 1]$ (every profile has `z[0, 0]` with `ub[j] = 1`). Return the tree:
     ```json
     {"v": j, "s": -0.5, "L": {}, "R": {"v": j, "s": 0.4, "L": {}, "R": {}}}
     ```
     Trace of `walk`:
     - Root splits $[0, 1]$ at `s = -0.5` $\to$ left box $[0, -0.5]$ (**empty**, skipped at L36), right box $[0.5, 1]$.
     - Right child splits $[0.5, 1]$ at `s = 0.4` $\to$ left box $[0.5, 0.4]$ (**empty**), right box $[1.4, 1]$ (**empty**).
     - `walk` returns `True` (`leaves=0, empty=3`) for **any** model, even trivially feasible ones!
     - **Fix:** Immediately after L40, enforce `if type(j) is not int or not (0 <= j < len(L)) or type(s) is not int: return False` (using `type(...) is int` rather than `isinstance(..., int)` to also reject `bool`).
  2. **CRITICAL EXPLOIT #2 — Silent omission of missing certificate files & zero exit code (`verify37.py` L57–64):**
     - L59: `if not os.path.exists(f): continue` silently skips any missing `.json.gz` file and prints `VERIFIED ok of tot certificate files` (L64) without comparing `tot` against `len(D[grp])`. A prover can simply omit every feasible or hard profile and still see `VERIFIED N of N certificate files` with exit status `0`!
     - Similarly, failures on L61 or L63 never set a nonzero process exit code (`sys.exit(1)`).
     - **Fix:** Treat missing files as `FAIL`, print `ok` vs `len(D[grp])`, and call `sys.exit(0 if ok == len(D[grp]) else 1)`.
  3. **Input-hygiene gaps in `leaf_ok` (`verify37.py` L15–16):**
     - `int(r)` allows negative row indices (indexes from the end of `rows`; still a valid row so not a soundness break, but should enforce `0 <= int(r) < len(rows)` and reject malformed keys).
     - `Fr(s)` accepts JSON floats (still converts to an exact rational, so valid as a multiplier, though rejecting non-string/non-int `s` and passing `parse_constant=None` to `json.load` to forbid `NaN`/`Infinity` is cleaner).
  4. **Operational trap — group names (`verify37.py` L2 vs `profiles37.json`):**
     - L2 documents `(group in ip, margin-none)`, whereas the actual keys in `profiles37.json` are `"ip"`, `"ip_margin"`, and `"margin"`. Running `verify37.py` with default arguments checks only `"ip"`, leaving `"ip_margin"` and `"margin"` unverified unless invoked explicitly on each.
  - *(Side note on `cmp37.py` L15, outside the verifier TCB: `if r[1]` drops empty unsatisfiable `R5` rows from `s1`, and comparing sorted coefficient multisets per row does not verify column-to-variable alignment across rows.)*

---

#### Question 6: What remains trusted (Trusted Computing Base beyond `verify37.py` + `vmodel37.py`)?

Even after patching the two critical bugs in `verify37.py` (L40–41 and L59) and verifying certificates for all profiles in `profiles37.json`, the following components remain **trusted**:

1. **Upstream structural reductions:**
   - Reduction to $6$-regular $H = G$ of girth $6$ at $n = 433$ ($|E| = 1299, \delta = 12$), plus the separate elimination of girth $\ge 7$ at $n = 433$ and all $6$-regular cases at $n \ge 434$.
   - The per-root facts assumed by `vmodel37.py`: $N_5(v) = \emptyset$, $p_3(y) \le 3$ (needed for `R3` and `l_i <= cp2 + 2*cp3 + e`), $f_x(i) \le 3$ (`FMAX = 3`, though vacuous on `profiles37.json`), and `cp2 = 2 => cp3 = 0, lam2 = 0` (needed for `R6`).
2. **Completeness of the 276,472-profile enumeration:**
   - That the enumeration script generates *every* feasible root profile $(cp_2, cp_3, e, \lambda_2, n_{111}, n_{222}, n_{333}, \text{types}, E)$ of a $6$-regular girth-$6$ $4$-clique at $n = 433$ without missing any case.
3. **Soundness of all pre-IP filters (Stage 1 / Stage 2 / margin & hand theorems):**
   - `profiles37.json` contains only the residual profiles left over for IP certification (`"ip"`, `"ip_margin"`, `"margin"`). The elimination of the other ~276k profiles via global averaging, the Round-19 local Minkowski split, the $K_6$ bound, KST/balance contrasts, and any hand theorems is **not** re-checked by `verify37.py`.
4. **Export pipeline from enumeration pickles to `profiles37.json`:**
   - That every unkilled profile was exported faithfully without dropping entries, altering counts/types/`E`, or emitting unsorted `E` keys.
5. **Execution & environment:**
   - Python 3 runtime and standard library (`json`, `gzip`, `fractions`, `math`), and confirming that `verify37.py` was actually run on **all** groups in `profiles37.json` with **zero** missing files.

---

## Task B: Brainstorm on the Stability Step ($\Delta = 6, t = 4, |E| \in [1297, 1306]$)

> **STATUS: ENTIRE SECTION B IS UNVERIFIED (BRAINSTORM ONLY).** All inequalities, constants, and proposed lemmas below are heuristic/exploratory and have not been proved or machine-checked.

### Key Diagnostic Before Choosing a Route (UNVERIFIED)

Let $G$ have $\Delta(G) \le 6$, $H = (S, E) \subseteq G$ be a clique in $L(G)^4$ with $|E| \in [1297, 1306]$, $\delta := 1311 - |E| \in [5, 14]$, $S_6 := \{v \in S : \deg_H(v) = 6\}$, and $n := |S|$.

1. **Why a purely local proof of "$H = G$ and $6$-regular" will fail (UNVERIFIED):**
   Imagine a hypothetical $6$-regular graph $G$ on $n = 435$ vertices ($|E(G)| = 1305$) that fails the $L(G)^4$-clique condition on only $8$ edge pairs; deleting one edge per bad pair yields $H \subsetneq G$ with $|E(H)| = 1297$ ($\delta = 14$), $|E(G) \setminus E(H)| = 8$, and $|S \setminus S_6| \le 16$. Every single-root identity `(ID)` (Lemma R8.2a) has budget $\delta = 14$, which easily absorbs a handful of non-$H$ edges and degree-$5$ vertices. Hence one cannot expect to force $H = G$ locally before invoking the multi-root $\mathcal{P}_0$ / 10-component obstruction!
2. **Two free structural levers we *do* already have (UNVERIFIED):**
   - **Maximality WLOG:** Because Theorem R8.3 already proves $|E(H')| \le 1306$ unconditionally for *all* $4$-cliques $H' \subseteq G$, we may replace $H$ by an inclusion-maximal $4$-clique in $L(G)^4$ and still remain in $|E| \in [1297, 1306]$. Then **every** non-$H$ edge $e \in E(G) \setminus E(H)$ has a witness edge $e' \in E(H)$ with $d_G(e, e') \ge 4$.
   - **Tight $(n, D_H)$ arithmetic:** Setting $D_H := \sum_{u \in S} (6 - \deg_H(u)) = 6n - 2|E| \in 2\mathbb{Z}_{\ge 0}$, $|E| \ge 1297$ immediately forces **$n \ge 433$**, and
     $$D_H = 6(n - 437) + 2\delta.$$
     In particular, at $n = 433$, $D_H \in \{0, 2, 4\}$ (at most **4** vertices outside $S_6$!); at $n = 434$, $D_H \in \{0, 2, \dots, 10\}$; at $n = 435$, $D_H \in \{0, 2, \dots, 16\}$.
   - **Isolation of $\mathrm{def}_G \ge 1$ from $S_6$:** By Theorem R8.2(1), every $v \in S_6$ has $\deg_G \equiv 6$ on $N_1(v)$, so **every** vertex $u$ with $\deg_G(u) \le 5$ satisfies $N_G(u) \cap S_6 = \emptyset$ and costs $8.5\,\mathrm{def}_G(u)$ at every $v \in S_6$ with $d_G(u, v) = 2$.

Below are three concrete attack routes exploiting these levers.

---

### Route 1 (UNVERIFIED): Global Double-Counting of `(ID)` over $S_6$ $\to$ Defect-Augmented Profiles on $S_{\text{clean}}$

**Idea:** Do not force $H = G$ first; instead, extend the Round-19/37 per-root profile + $\mathcal{P}_0$ Minkowski pipeline directly to $S_{\text{clean}} = \{v \in S_6 : N_1(v) \subseteq S_6\}$, using **global double-counting of `(ID)` over all $v \in S_6$** to crush the two parameters that killed R8.3 at $\delta \ge 5$: $R_{\text{clean}} = |S_6| / |S_{\text{clean}}|$ and the average non-$H$ / $\mathrm{def}_G$ cost per root.

**Why it should work (UNVERIFIED):**
- In R8.3 Step 1, $\sum_{u \in S \setminus S_6} \deg_H(u) \le \frac{160}{9}\delta$ came from a *single* root $v_0 \in S_6$, yielding $R_{\text{clean}} \le 3.1$ at $\delta = 14$.
- Summing `(ID)` over **all** $v \in S_6$, every deficient vertex $u \in S \setminus S_6$ contributes to `(ID)` at *almost every* root $v \in S_6$:
  - $u \in N_1(v) \cup N_2(v)$: pays $\ge \frac{1}{2}\mathrm{def}_H(u)$ (splitting non-$H$ edge costs $1/2$ per endpoint; $\mathrm{def}_G$ pays $8.5$ in $N_2$);
  - $u \in N_3(v)$: pays $\ge \frac{3}{16}\mathrm{def}_H(u)$ (half of $\frac{3}{8}$ from $E_{G \setminus H}(N_3, A_4)$, and $\frac{3}{2}$ from $\mathrm{def}_G$);
  - $u \in A_4(v)$: pays $y_{k_v(u)} \mathrm{def}_H(u) \ge \frac{1}{10}\mathrm{def}_H(u)$ (purely vertex-based, no splitting needed; and on the bulk of $A_4(v)$ where $k_v(u) = 3$, $y_3 = \frac{1}{2}$);
  - $u \in R_4(v)$: only possible if every $H$-neighbor $w$ of $u$ lies in $V_6(v)$ with $q(w) \ge 1$ (hence $w_4(w) > m(w)$ and cost $\ge 3$ in `(ID)`).
- Similarly, every non-$H$ edge $e \in E(G) \setminus E(H)$ touching $B_3(S_6)$ is seen at distance $\le 3$ by many roots $v \in S_6$, paying $\ge \frac{3}{8}$ per root where it lies in $E_{G \setminus H}(N_3, A_4)$ and $1$–$3$ when closer.
- Dividing by $|S_6|$ bounds $D_H$ and the global count of near non-$H$ edges by a small multiple of $\delta$, which both (a) keeps $R_{\text{clean}}$ close to $1$, and (b) shows that a large subset of $S_{\text{clean}}$ has small *per-root* defect cost $\delta_{\text{def}}(v)$, allowing the Round-19 local Minkowski split $D = M + \varepsilon$ + AM-GM linearization to absorb the defects.

**First Lemma Needed (UNVERIFIED — *Global Defect-Amplification Lemma*):**
> For any $4$-clique $H = (S, E) \subseteq G$ with $\Delta(G) \le 6$ and $\delta = 1311 - |E| \le 14$:
> 1. Prove an explicit upper bound on $\frac{1}{|S_6|} \sum_{v \in S_6} |R_4(v) \cap S|$ (and on $\max_{u \in S \setminus S_6} |\{v \in S_6 : u \in R_4(v)\}|$), using the $V_6(v)$ cost $\ge 3$ and $w_4 > m$.
> 2. Double-count $\sum_{v \in S_6} \text{(ID)}_v = \delta |S_6|$ (optimizing $\gamma \in [5/8, 1]$ and using $y_k \ge \frac{3}{20}k - \frac{1}{20}$ on $A_4(v)$ together with a geodesic double-count for $\sum_{v \in S_6} k_v(u)$) to get explicit constants $C_1, C_2$ such that $D_H \le C_1 \delta$ and $\sum_{u \in S \setminus S_6} \deg_H(u) \le C_2 \delta$, strictly improving R8.3's $\frac{160}{9}\delta$ and bounding $R_{\text{clean}}$ tightly across $\delta \in [5, 14]$.

---

### Route 2 (UNVERIFIED): Exact $(n, D_H)$ Stratification + Perturbation Reduction to the $6$-Regular Margins

**Idea:** Exploit the exact identity $D_H = 6(n - 437) + 2\delta$ ($n \ge 433$) to split the problem cleanly into **high-$n$ ($n \ge 436$)** vs **low-$n$ ($n \in \{433, 434, 435\}$)**:
- **High-$n$ regime ($n \ge 436$):** Increasing $n$ above $437$ is expensive in `(ID)`. In any root $v \in S_6$, $|N_3(v)| \le 150$, so $n = |S| > 437$ requires $|A_4(v) \cap S| + |R_4(v) \cap S| > 250$. Since $\sum_{A_4} w_4 \le 750$, every extra vertex above $250$ requires $w_4(x) \le 2$ (or $x \in R_4$). Under F2 edge balancing, $k = 2$ vertices with $d = 0$ force two $k = 4$ vertices (net change to $|A_4|$ is $+\frac{1}{3} - \frac{2}{3} < 0$!), so positive excess $n - 437 > 0$ can *only* be bought by large $\mathrm{def}_H$ on $k \in \{0, 1, 2\}$ vertices — which simultaneously drives $D_H = 6(n - 437) + 2\delta$ up rapidly! Combining an F2-potential upper bound $n - 437 \le \alpha_n \delta$ with the lower bound on $D_H$ from Route 1's double-count should eliminate large $n$ directly (possibly all $n \ge 436$, or at least $n \ge 438$).
- **Low-$n$ regime ($n \in \{433, 434, 435\}$):** Here $D_H$ is *already* tiny ($D_H \le 4$ at $n = 433$, $D_H \le 10$ at $n = 434$, $D_H \le 16$ at $n = 435$)!
  - Even better: if $G$ has very few non-$H$ edges near $S_6$ (bounded via maximality + `(ID)` double-counting), then the vast majority of roots $v \in S_6$ see **zero** non-$H$ edges and **zero** $\mathrm{def}_G > 0$ vertices inside $B_3(v)$, and behave as a $6$-regular root with at most $O(D_H)$ perturbed vertices in $A_4(v)$.
  - At $n = 435$ and $n = 434$, the $6$-regular Stage-2 margins are already deeply negative (e.g. worst margin $-771$ at $n = 435$ in Round 19), so an $O(D_H / n)$ perturbation from $\le 16$ deficient vertices can be absorbed directly into the existing $6$-regular AM-GM average without re-solving from scratch!
  - At $n = 433$ ($|E| \in \{1297, 1298\}$), $D_H \in \{2, 4\}$ means $H$ differs from $6$-regular at **only 1–4 vertices**; here one can run the exact Round-37 profile/IP framework allowing just $D_H \in \{2, 4\}$ missing $H$-half-edges.

**First Lemma Needed (UNVERIFIED — *Exact $(n, D_H)$ Ceiling & Clean-Ball Fraction Lemma*):**
> For every $4$-clique $H = (S, E) \subseteq G$ with $\Delta(G) \le 6$ and $\delta = 1311 - |E| \le 14$:
> 1. Find an F2 edge potential $p = (p_0, \dots, p_6)$ ($p_k + p_{k'} \le 0$ for $k + k' \ge 6$) and constant $\alpha_n$ (verified in exact `Fraction` arithmetic over all $(k, w, m, d)$ vertex types, just like `verify_r8.py` `[5a]`) proving
>    $$n - 437 \;\le\; \alpha_n \delta \quad \text{(and ideally } 6(n - 437) \text{ vs } D_H\text{-cost in (ID))}.$$
> 2. Using maximality of $H$ in $L(G)^4$ (every $e \in E(G) \setminus E(H)$ has a witness $e' \in E(H)$ at $L(G)$-distance $\ge 5$), bound the number of roots $v \in S_6$ whose depth-$3$ ball $B_3(v)$ contains any vertex of $S \setminus S_6$ or any non-$H$ edge, as an explicit function of $(n, D_H, \delta)$.

---

### Route 3 (UNVERIFIED): Joint-Budget $\mathcal{P}_0$ Optimization (Extending R8.3 Past $\delta = 4$) + Krein Diagnostic for a $t = 4$ $K_4$-Type Spectral Test

**Idea:** Two complementary profile-free attacks aimed at killing as much of $\delta \in [5, 14]$ as possible unconditionally (ideally knocking out $\delta \in [5, 10]$, i.e. $|E| \in [1301, 1306]$, leaving only $|E| \in [1297, 1300]$ for Route 2):

- **Route 3A (Joint-Budget $\mathcal{P}_0$ Optimization with Local Split):**
  Theorem R8.3 already works unconditionally for non-regular $H \subsetneq G$ up to $\delta = 4$, and loses at $\delta \ge 5$ for three fixable reasons:
  1. It bounds $T(v) \le 4\delta$, $\|E_{\text{bad}}(v)\|_F \le \frac{10}{3}\delta$, and $U_{\max}(\delta) = 28\delta^2$ **independently**, ignoring budget conservation $L_2(v) + L_3^{(5/8)}(v) + D_{\text{non-}H}^{(5/8)}(v) + S_4^{(5/8)}(v) = \delta$. For instance, a root paying $9$ for two $C_6$'s ($cp_2 = 2$) has only $\delta - 9 \le 5$ left for $S_4$ and $D_{\text{non-}H}$!
  2. It uses global $U_{\max}(\delta)$ instead of the Round-19 **local Minkowski split** $D = M + \varepsilon$ (which closed girth-$7$ regular at $\delta = 12$).
  3. It drops the $C_6$ double-counting bound already sketched in `R8.md` §6 ($\overline{3\,\#C_6(H[B^*])} \le \frac{500}{6}\overline{c_6}$, which alone stays $< 250 < 312.5$ even at $\delta = 12$!).
  Replacing R8.3's separate worst-case bounds by a single finite exact optimization over the integer defect tuple $(cp_2, cp_3, e_{\text{lat}}, \mathrm{def}_G^{(2)}, \mathrm{def}_G^{(3)})$ plus the remaining $S_4 + D_{\text{non-}H}$ budget—using the Round-19 girth-$6$ row identity extended with non-regular/non-$H$ error terms—should push the unconditional profile-free bound well past $1306$ (shrinking the gap to Route 2).

- **Route 3B (Diagnostic First: Krein Check for a $t = 4$ Analog of `T_STABILITY.md`'s $K_4$ Test):**
  In `T_STABILITY.md`, the $t = 3$ non-regular stability proof bypassed regularity reductions completely by applying a PSD Schur-product test $K_4 = \mathrm{tr}((G_\psi \circ G_\psi)\, h(A/\Delta)) \ge 0$ on the core $C$ (here $C = S_6$ directly, with $\zeta = 0$!).
  - **Crucial caveat (UNVERIFIED):** At $t = 3$, $K_4$ worked because the formal extremal array had a *strictly negative* formal value ($-\frac{81}{64}$). At $t = 4, \Delta = 6$, the idealized distance-regular array $\{6, 5, 5, 5; 1, 1, 1, 3\}$ (`DELTA6_17.md` §2) has *positive* (non-integer) formal multiplicities (`29.40, 127.98, 166.29, 112.33`).
  - Before designing a $t = 4$ $K_4$-style test on $G[S_6]$, compute the Krein parameters $q_{ij}^k$ of the $5$-class Bose-Mesner algebra for $\{6, 5, 5, 5; 1, 1, 1, 3\}$:
    - If **some $q_{ij}^k < 0$**, a $K_4$-style PSD Schur test on $S_6$ has a strictly negative formal main term and can be turned into a profile-free stability contradiction (just like `T_STABILITY.md`, but much cleaner since $\Delta = 6$ is fixed and $\zeta = 0$ on $S_6$!).
    - If **all $q_{ij}^k \ge 0$**, then no pure distance-matrix Schur test can separate $\{6, 5, 5, 5; 1, 1, 1, 3\}$ from real graphs, confirming that the $\mathcal{P}_0$ / 10-component cubic-Moore obstruction (Routes 1, 2, 3A) is essential.

**First Lemma Needed (UNVERIFIED — *Non-Regular Girth-6 Row Identity + Krein Check*):**
> 1. **(For 3A):** Extend the Round-19 girth-$6$ row identity (`BEYOND_2T.md` 19.3) from $6$-regular $H = G$ to any root $v \in S_{\text{clean}}$ in a general $(G, H)$ with $\delta \le 14$, adding the explicit nonnegative error terms from $\mathrm{def}_G$ on $N_2(u_i), N_3(u_i)$ and $D_{\text{non-}H}(u_i)$, and prove the corresponding $C_6$ double-count $\sum_{v \in S_{\text{clean}}} 3\,\#C_6(H[B^*(v)]) \le C \sum_{u \in S_6} c_6(u)$ on $S_{\text{clean}}$.
> 2. **(For 3B, 10-minute diagnostic):** Compute the exact Krein parameters $q_{ij}^k$ of the formal association scheme $\{6, 5, 5, 5; 1, 1, 1, 3\}$ to decide immediately whether a $t = 4$ $K_4$-style PSD test is viable or provably blocked.
