# Independent Fresh Check: `STRC6/LARGE_DELTA_OUTLINE_v2.md`

- **Status:** COMPLETE
- **Date:** 2026-11-29 (PST)
- **Reviewer:** Fresh, independent session (`OUTV`, paper-only + tiny bounded Python checks via `run_low_d5.sh`)
- **Target Document:** [LARGE_DELTA_OUTLINE_v2.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_v2.md) (675 lines; sha256 `06860fa902789e517a599f563d517246274467773cf680d7b6601cef8fc991a2`)
- **Reference Inputs Checked Against:** [LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md), [LARGE_DELTA_OUTLINE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE.md) (v1), [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md), [check_F.py](file:///workspace/research/STRC6/ffam/check_F.py), [check_F.out](file:///workspace/research/STRC6/ffam/check_F.out), [D2B_AUDIT.md](file:///workspace/research/STRC6/D2B_AUDIT.md), [D1_PRIOR_WORK.md](file:///workspace/research/STRC6/D1_PRIOR_WORK.md), [RESULT_D5_v2.md](file:///workspace/research/STRC6/RESULT_D5_v2.md), [PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md), [strongclique_subm.tex](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex), [Main_2020_3_22.tex](file:///workspace/research/STRC6/sources/2003.10139/Main_2020_3_22.tex).
- **Rules Compliance:** Read-only except `STRC6/LARGE_DELTA_OUTLINE_v2_CHECK.md` (+ `.sha256`) and `/tmp/outv/`. No Lean, SAT, installs, deletions, sends, posts, or web access. Untouched: W=29, `memacct.py`, the guard, LTS189.

---

## Section 1: Verification of Critique Findings (All 6 MAJOR + 6 MINOR + §6.3–6.4)

Each finding from [LARGE_DELTA_OUTLINE_CRITIQUE.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_CRITIQUE.md) was checked directly against the exact quoted lines of [LARGE_DELTA_OUTLINE_v2.md](file:///workspace/research/STRC6/LARGE_DELTA_OUTLINE_v2.md) (and cross-checked mathematically for soundness and regressions).

### 1.1 MAJOR Findings (`F2, F4, F5, F6, F10, F11`)

1. **F2 (MAJOR — Broken Tutte-to-Tutte–Berge apex reduction & L19 LOC / `matchingNumber_le`):**
   - **v2 lines quoted:**
     - `lines 162–166`: *"Set matching deficiency $q := |V(H)| - 2\mu(H) \ge 0$. If $q = 0$: take $U = \emptyset$... If $q = 1$: take $U = \emptyset$... If $q \ge 2$: form $H' := H \vee K_{q - 2}$ by adding **$q - 2$** universal apex vertices $A$ (note: adding $q$ apices would give $H'$ a 1-factor and yield nothing!). Then $|V(H')| = 2(|V(H)| - \mu(H) - 1)$ is **even**, and $H'$ has **no** 1-factor... By Tutte's 1-factor theorem, $\exists S' \subseteq V(H')$ with $o(H' - S') > |S'|$, hence by even parity $o(H' - S') \ge |S'| + 2 \ge 2$... Setting $U := S' \setminus A \subseteq V(H)$ gives $o(H - U) = o(H' - S') \ge (|U| + q - 2) + 2 = |U| + |V(H)| - 2\mu(H)$..."*
     - `line 492` (L19): *"splitting on deficiency $q := |V(H)| - 2\mu(H) \in \{0, 1\}$ ($U = \emptyset$) vs. $q \ge 2$ (adding **$q - 2$** universal apex vertices, Finding F2) — plus `matchingNumber_le` (~20 LOC) bridging L16 to $\mu(H) \le 2k - 1$... Medium–Hard (~200–350 LOC) if Mathlib has Tutte; else **Hard (~600–1,000 LOC)** from scratch"*
     - `line 543` (W4): *"corrected v1's broken $q$-apex reduction to split on deficiency $q = |V(H)| - 2\mu(H) \in \{0, 1\}$ ($U = \emptyset$) vs. $q \ge 2$ (adding **$q - 2$** universal apices)."*
   - **Independent check:** **FIXED** mathematically (all three cases $q = 0$, $q = 1$, $q \ge 2$ including $q = 2$ where $A = \emptyset$ verified in Section 2 below). Note per brief: pinned Mathlib **does** have `SimpleGraph.tutte` (but no matching number / Tutte–Berge), which places L19 in the `~200–350 LOC` branch — though L19/W4 should still note the need to define `matchingNumber` and prove the easy upper bound $o(H - U) - |U| \le |V(H)| - 2\mu(H)$ explicitly (see Section 4).

2. **F4 (MAJOR — §3.2 Barrier G1 sublinear bottleneck & Barrier G2 exact-$C_k$ citation):**
   - **v2 lines quoted:**
     - `line 442`: *"However, across the **entire sublinear regime $1 \le d \le \varepsilon k$** (all $1 \le d = o(k)$, e.g. $d = \sqrt{k} \implies \Delta = \Theta(k^{3/2})$ — **not** merely $d = O(1)$!), $\frac{(2k-1)(k-1)}{d} = \omega(k)$ remains the true bottleneck (Finding F4)."*
     - `line 451`: *"Whenever $F$ contains an **exact $k$-cycle $C_k$**... (Finding F4 correction: Erdős–Gallai / Woodall only guarantee cycles of length **$\ge k$**, not exact $C_k$. Guaranteeing an exact $C_k$ requires **exact cycle-length Turán $\mathrm{ex}(n', C_k)$** — Bondy–Simonovits for even $k$, and Bondy–Bollobás pancyclicity / bipartite-vs-nonbipartite decomposition for odd $k$... Moreover, Regime 1 only fires when $m_G \gtrsim k^2$, handing the entire medium-density range $k \le m_G \lesssim k^2$ — including $G[U] = K_{k-1} \sqcup K_k$ — cleanly to Regime 3!)"*
     - `line 545` (W6): reflects both G1 and G2 updates.
   - **Independent check:** **FIXED.** Both inaccuracies are accurately corrected and propagated to W6 (`line 545`) and S1 (`line 567`).

3. **F5 (MAJOR — Decoupled L22, $I_0$-parameterized L23 with `min(|A|,|B|) ≤ k - 2`, new L32b `k3_u4_accounting`):**
   - **v2 lines quoted:**
     - `lines 335–340`: explicitly treats $C_0 = \emptyset$ ($|E(H)| \le 4\Delta \le 5\Delta - 10$ for $\Delta \ge 10$) and $r_x^{C_0}$ accounting (`|N_H(x) ∩ I_0| = Δ - d_x - c_x - (e_x - r_x^{C_0}) ≥ Δ - d_x - c_x - e_x`, `|S_x^0| ≤ Δ - d_x - c_x`).
     - `line 495` (L22): *"Decoupled from L19 (Finding F5): For **any** vertex cover $U \subseteq V$ of $H$ with $|U| = 2k - 1$..."* (`Depends On: L18`).
     - `line 496` (L23): *"Parameterized over arbitrary $H$-independent $I_0 \subseteq V \setminus U$ (Finding F5)... **explicitly exporting** $\min(|A|, |B|) \le k - 2$ and $|S_u^0 \cap S_v^0| \ge \min(|N_u^0|, |N_v^0|) - (k - 2)$ (in $\mathbb{Z}$)."* (`Depends On: L4, L18`).
     - `line 512` (L32b): *"`k3_u4_accounting` | **NEW (Finding F5):** For $k = 3, |U| = 4, d = 1$: handles both $C_0 = \emptyset$... and nontrivial $C_0$... proving $|E(G[U])| + m_{\mathrm{ex}} + e + (3 - |E(C_0)|) \le 12 - \Delta$ and the $r_x^{C_0}$-safe identities..."* (`Depends On: L18, L19`).
     - `lines 513, 521–523`: L33, L36, L37 all list `L32b`; L38 uses decoupled L22 + L23 on $V(C_0)$.
   - **Independent check:** **FIXED** (with a small dependency polish for L33/L34/L40/L28b noted in Section 4).

4. **F6 (MAJOR — Unfeasible naive `decide` reflection for L30 and L37):**
   - **v2 lines quoted:**
     - `line 27` (Changes table): *"Drop unfeasible naive kernel `decide` reflection for L30 (`205,184` labeled `(G[U], e)` tuples; note: independent exact check of $\sum_{m=1}^{10}\binom{10}{m}\binom{m+4}{5}$ gives `205,184`, correcting the critique's `507,604` slip while confirming the same `-M 3000` infeasibility) and L37 (`56,320` $P_3$ tuples / `61,191` total)..."*
     - `line 509` (L30): *"Committed to the 4-case algebraic hand proof (`D2B_AUDIT` §1.8, zero `decide` — Finding F6: raw `Fin 5` reflection spans `205,184` labeled tuples and blows `-M 3000`)."*
     - `line 522` (L37): *"Drop naive `Fin 4` kernel `decide` (`56,320` $P_3$ tuples / `61,191` total — Finding F6); use canonical 11-graph symmetry reduction + algebraic $c$-vector pruning (`< 1,000` checks) or direct algebraic proof."*
     - `line 544` (W5): updated identically.
   - **Independent check:** **FIXED** (and v2's arithmetic correction `205,184` vs critique's `507,604` is independently verified in Section 2/5 below via exact Python computation!).

5. **F10 (MAJOR — Disproved v1 Rank #4 replaced by $F_{k, a, \Delta}$ & Stronger Target S2):**
   - **v2 lines quoted:**
     - `lines 105–112`: introduces $F_{k, a, \Delta}$ ($1 \le a \le k - 1$, $w = 2k - 2a$, $\Delta \ge 2k - 2$), exact edge formula $(2k^2 - 3k + a) + (2k - a)(\Delta - (2k - 2))$, $a = k - 1$ giving $2k^2 - 2k - 1 = (2k-1)(k-1) + (k - 2)$ at $\Delta = 2k - 2$, and $(k - 1)$-family tie at $\Delta = 2k - 1$.
     - `line 456` (Barrier G3), `lines 579–588` (New Rank #3 / S2), `lines 664–667` (Plan Item 4): all updated consistently.
   - **Independent check:** **FIXED** (full cross-check against `CANDIDATE_F.md` and Python brute force in Section 3 below).

6. **F11 (MAJOR — Fold v1 Rank #2 into Target Theorem 1B; fix reversed Rank #5(1); use CvBKP Thm. 20(i) shortcut for $P_\ell$-free):**
   - **v2 lines quoted:**
     - `lines 81–84`, `lines 348–365` (§2.6), `line 502` (L28b): folds Target Corollary 1B′ (linear-gap stability + uniqueness for $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$) directly into Target Theorem 1B (correctly using $|\bigcap S_v| \ge k$ rather than the critique's `k + 1` slip).
     - `lines 599–606` (New Rank #5): fixes construction to *"$K_{k - 1, \Delta_A}$ (with $k - 1$ vertices in $A$ and $\Delta_A$ vertices in $B$) plus $\Delta_B - (k - 1)$ pendant edges attached at one vertex $b_0 \in B$"*.
     - `lines 558–568` (New Rank #1 / S1): incorporates CvBKP Thm. 20(i)–(ii) (`strongclique_subm.tex:582–642`) 15-line greedy path cover for $P_\ell$-free and $\{C_{\ell-1}, C_\ell, C_{\ell+1}\}$-free.
   - **Independent check:** **PARTIALLY FIXED WITH REGRESSION / NEW BUG FOUND IN NEW RANK #1 (S1)!**
     - (a) Folded Corollary 1B′ (§2.6) is algebraically sound (with a minor Lean-table parameterization note on L25/L28b).
     - (b) Reversed bipartite construction in Rank #5 (`line 603`) is **FIXED** and checked exact.
     - (c) **NEW MAJOR FINDING [V1]** in S1 (`lines 560, 562–563, 565`): the stated "full repaired boundary $\Delta \ge \ell - 3$" for $P_\ell$-free (`line 560`) is **FALSE** — in fact $K_{\ell - 1}$ ($\Delta = \ell - 2$, $|V| = \ell - 1 < \ell$, hence $P_\ell$-free!) beats $(\ell - 3)\Delta - \binom{\ell - 3}{2}$ by **$+1$** for **every $\ell \ge 5$** (and $C_4$ beats it at $\ell = 5, \Delta = 2 = \ell - 3$), while $F_{k, k-1, 2k-2}$ beats S1(3) at $\Delta = \ell - 3 = 2k - 2$ for every odd $\ell = 2k + 1 \ge 7$ (detailed in Section 3.2 below; S1's $O(\ell^2)$ and $C\ell$ large-$\Delta$ tiers themselves are sound).

### 1.2 MINOR Findings (`F1, F3, F7, F8, F9, F12`) & §6.3–6.4

- **F1 (`lines 56, 138`):** `line 56` defines $\Delta(G) := \max(\{0\} \cup \{\deg_G(v) : v \in V\})$; `line 138` notes RHS $\ge 1$ forces $S \neq \emptyset, |V(H)| \ge 2$. **FIXED.**
- **F3 (`lines 410–421, 524, 542`):** `line 420` adds explicit multi-component superadditivity check for $h' = (0, 3, 10, 17, 26, 33)$ over all partitions of $5$; `line 414` gives the elementary connected-component proof of $\mathrm{ex}(d, P_5) \le \lfloor 3d/2 \rfloor$ (independently verified both analytically and exhaustively on $m = 5, 6$ in Sections 2.3 & 5); `line 524` adds `L19, L32` to L39's `Depends On`. **FIXED.**
- **F7 (`lines 64, 235, 491`):** L18 defines ambient `H : SimpleGraph V` (`H.Adj u v ↔ s(u, v) ∈ S`), making `H ≤ G` definitional, isolated vertices $v \in V \setminus V(H)$ have $t_C = 0$ and never enter any Tutte–Berge barrier $U$ (independently verified in Section 2.1), and $r_x^{\mathrm{out}}$ absorbs into $r_x^I$. **FIXED.**
- **F8 (`lines 500–501`):** L27 revised to `Hard (~250–380 LOC)` and `Depends On: —`, with `L4` moved to L28. **FIXED.**
- **F9 (`lines 475, 484, 497, 501, 503, 511, 523`):** All 7 table polishes checked line-by-line: L7 `~100 LOC` (`line 475`), L16 adds `cckp_lemma43_fin` (`line 484`), L24 simplified greedy connected-prefix list `~40–60 LOC` (`line 497`), L28 adds `L4, L18, L19, L20` (`line 501`), L29 exact `maxDegree = Δ` (`line 503`), L32 `n ≤ 2t + 1` (`line 511`), L38 adds `L19` (`line 523`). **FIXED.**
- **F12 (`lines 112, 388–392, 397–402, 407, 429–430, 521, 523, 546`):** `line 112` qualifies $G_3^{(1)}$ tie as unverified local observation; `line 397` clarifies R2 Claim B when $w_1$ sees both $q, r$; `line 398` uses uniform R2 Claim C cycle; `line 407` tightens R3 consequence to $\Delta \ge 5$; `lines 399–401, 521` incorporate sharpened $2\Delta + 10$ ($\Delta \ge 7$) $K_3$-killer; `lines 388–392, 546` incorporate analytical W7 closure of $|U| = 5$ at $\Delta = 6$. All independently re-verified sound in Section 2.3. **FIXED.**
- **§6.3–6.4 & §5.2 (`lines 534–675`):** Re-ranking (New Ranks #1–#6), §6.1 first step + `1,044`-graph test, Section 5 status updates, and Section 7 Plan Items 1–5 all incorporated cleanly.

---

## Section 2: Independent Recomputation of Steps 1–7, Tutte–Berge, $k = 3$ Numerics, R1–R4, $\Delta_0^{\mathrm{quad}}(k)$, and §2.6

Every constant, algebraic identity, and inequality in `LARGE_DELTA_OUTLINE_v2.md` Sections 1–3 (`sha256: 06860fa902789e517a599f563d517246274467773cf680d7b6601cef8fc991a2`) was independently re-derived by hand and cross-checked computationally via `/tmp/outv/check_v2.py` and `/tmp/outv/check_v2_adversarial.py` (executed through `run_low_d5.sh 250`, rc `0`).

### 2.1 Step 1 (CCKP Lemma 4.3) & Step 2 (Tutte–Berge Derivation)
- **Step 1 (`lines 142–155`):** Matches `CORRECTED_PROOF_v2.md` and `cckp43/PLAN.md` accurately (all repairs L1–L3, L4a–d, $k \ge 3$ requirement, $k = 2$ failure). No regressions.
- **Step 2 (`lines 159–180`, Tutte–Berge $(q - 2)$-apex derivation):**
  - Let $q := |V(H)| - 2\mu(H) \ge 0$.
  - **$q = 0$:** $H$ has a 1-factor $\implies$ every component has even order $\implies o(H) = 0$; $U = \emptyset$ gives $\frac{1}{2}(|V(H)| + 0 - 0) = \mu(H)$.
  - **$q = 1$:** $|V(H)| = 2\mu(H) + 1$ is odd $\implies o(H) \ge 1$; the easy direction $o(H - U) - |U| \le |V(H)| - 2\mu(H)$ at $U = \emptyset$ gives $o(H) \le 1$, so $o(H) = 1$ and $U = \emptyset$ attains equality.
  - **$q \ge 2$:** Form $H' := H \vee K_{q - 2}$ by adding $q - 2 \ge 0$ universal apex vertices $A$ (including edge case $q = 2$, where $A = \emptyset$ and $H' = H$).
    - Parity: $|V(H')| = |V(H)| + (q - 2) = 2(|V(H)| - \mu(H) - 1)$ is even.
    - No 1-factor: any 1-factor of $H'$ matches at most $q - 2$ vertices of $H$ to $A$, leaving $\ge |V(H)| - (q - 2) = 2\mu(H) + 2$ vertices to be matched inside $H$, contradicting the maximality of $\mu(H)$.
    - Tutte's 1-factor theorem (`SimpleGraph.tutte` in pinned Mathlib) yields $S' \subseteq V(H')$ with $o(H' - S') > |S'|$. Since $|V(H')|$ is even, $o(H' - S') \equiv |V(H')| - |S'| \equiv |S'| \pmod 2$, forcing $o(H' - S') \ge |S'| + 2 \ge 2$.
    - Apex inclusion: if any $a \in A \setminus S'$, then $H' - S'$ is nonempty and connected (every vertex sees $a$), so $o(H' - S') \le 1 < 2$, contradiction. Hence $A \subseteq S'$.
    - Setting $U := S' \setminus A \subseteq V(H)$ gives $H' - S' = H - U$ and $o(H - U) = o(H' - S') \ge (|U| + q - 2) + 2 = |U| + |V(H)| - 2\mu(H)$, matching the easy direction and proving exact equality!
  - **Ambient graph / isolated vertex property (Finding F7, `lines 64, 235, 491`):** Independently verified: if $v_0 \in V$ is isolated in $H$ and $v_0 \in U$, removing $v_0$ from $U$ lowers $|U|$ by $1$ and increases $o(H - U)$ by $1$ (keeping $\sum t_C$ unchanged), giving $|U \setminus \{v_0\}| + \sum t_C = \mu(H) - 1 < \mu(H)$, contradicting the easy bound $\mu(H) \le |U'| + \sum t_C$. Thus no isolated vertex in $V \setminus V(H)$ can ever belong to a Tutte–Berge barrier $U$.
  - **Computational stress-test (`/tmp/outv/check_v2.py` §4):** Tested across `308` small + random + edge-case graphs ($n \in [0, 9]$, covering $q = 0..9$, empty graph, isolated vertices, disconnected graphs): `0` failures in the easy direction, isolated-vertex non-membership, or $(q - 2)$-apex Tutte violator correspondence.
  - **Superadditivity (`lines 174–180`):** $f(t) = \binom{2t+1}{2} = 2t^2 + t$ satisfies $f(0) = 0$, strictly increasing on $\mathbb{Z}_{\ge 0}$, $f(a+b) - f(a) - f(b) = 4ab \ge 0$; values at $d = 0..5$ are `0, 3, 10, 21, 36, 55`. Exact.

### 2.2 Steps 3–7, $\Delta_0^{\mathrm{crude}}(k)$, $\Delta_0^{\mathrm{quad}}(k)$, and §2.6 Stability Corollary
- **Step 3 (`lines 184–207`):**
  - $|E(H)| \le (2k - 1 - d)\Delta + d(2d + 1) \le (2k - 1)\Delta - (2k - 1)(k - 1) \iff \Delta \ge g_k(d) = 2d + 1 + \frac{(2k-1)(k-1)}{d}$.
  - $g_k''(d) = \frac{2(2k-1)(k-1)}{d^3} > 0$, endpoint values $g_k(1) = 2k^2 - 3k + 4$, $g_k(2k - 1) = 5k - 2$, difference $2(k - 1)(k - 3) \ge 0$ for $k \ge 3$.
  - Exact $k = 3$ raw table (`lines 201–205`):
    - $|U| = 4, d = 1, f = 3, g_3 = 13.00 \to \mathbf{13}$
    - $|U| = 3, d = 2, f = 10, g_3 = 10.00 \to \mathbf{10}$
    - $|U| = 2, d = 3, f = 21, g_3 = 10.3333 \to \mathbf{11}$
    - $|U| = 1, d = 4, f = 36, g_3 = 11.50 \to \mathbf{12}$
    - $|U| = 0, d = 5, f = 55, g_3 = 13.00 \to \mathbf{13}$
  - General-$k$ Step 3 raw values (`line 207`): `13, 24, 39, 58, 81, 108` for $k = 3..8$. Exact match.
- **Step 4 (`lines 215–235`):**
  - $|E(H)| = (2k - 1)\Delta - \binom{2k-1}{2} + m_G + m_{\mathrm{ex}} - s$, $s = 2m_{\mathrm{ex}} + e$, $m_G - m_{\mathrm{ex}} - e \ge 1 \implies m_G \ge 1$, $e \le m_G - 1 \le 2k^2 - 3k$, $s \le m_G + m_{\mathrm{ex}} - 1 = \binom{2k-1}{2} - |E(H[U])| - 1 \le 2k^2 - 3k$.
  - Cancellation: $|N_x| = \Delta - (e_x + d_x)$, $|N_x| \le |S_x| = |N_x| + r_x^I \le \Delta - d_x$. Exact.
- **Step 5 (`lines 237–247`):**
  - $A = N_u \setminus S_v, B = N_v \setminus S_u$ disjoint from $\{u, v\}$ and each other; $G[A, B]$ complete bipartite (subtracting $N_G$ essential); $k \ge 3$ gives $C_{2k}$ if $|A|, |B| \ge k - 1$; hence $\min(|A|, |B|) \le k - 2$ and $|S_u \cap S_v| \ge \Delta - \max(d_u + e_u, d_v + e_v) - (k - 2)$. Exact.
- **Step 6A (`lines 252–259`):**
  - $|S_x \setminus S_y| \le \max(e_x, e_y + d_y - d_x) + (k - 2) \le s + 3k - 5$; $|\bigcap_{v \in V(T)} S_v| \ge \Delta - ks - (3k^2 - 6k + 2) \ge k$ at $\Delta \ge \Delta_0^{\mathrm{crude}}(k) = 2k^3 - 5k + 2$ (`41, 110, 227, 404, 653, 986` for $k = 3..8$). Exact.
- **Step 6B (`lines 261–280`, $\Delta_0^{\mathrm{quad}}(k) = \frac{7k^2 - 13k + 6}{2}$):**
  - Asymmetric edge bound: $|A| \le k - 2 \implies |N_x \setminus N_y| \le (k - 2) + r_y^I \le e_y + (k - 2)$; $|B| \le k - 2 \implies |S_x \cap N_y| = |N_y| - |B| \ge \Delta - d_y - e_y - (k - 2)$ and $|N_x \setminus N_y| \le |S_x| - |S_x \cap N_y| \le e_y + (d_y - d_x) + (k - 2)$. Unified: $|N_x \setminus N_y| \le e_y + \max(0, d_y - d_x) + (k - 2)$ ($e_x$ cancels!).
  - Root-independence identity: $d_{v_1} + \sum_{(x \to y)} \max(0, d_y - d_x) = \sum_{v \in V(T)} d_v - \sum_{xy \in E(T)} \min(d_x, d_y) \le \sum_{v \in V(T)} d_v$.
  - Double-counting: $m_G - \sum_{v \in V(T)} \bar{d}_v = |E_{\mathrm{out}}| - |E_{\mathrm{in}}| \le \binom{k-1}{2} - (k - 1)$, giving $\sum_{v \in V(T)} (e_v + d_v) \le \frac{5k^2 - 9k + 2}{2}$ and $|\bigcap_{v \in V(T)} S_v| \ge \Delta - \frac{7k^2 - 15k + 6}{2} \ge k \iff \Delta \ge \Delta_0^{\mathrm{quad}}(k) = \frac{7k^2 - 13k + 6}{2} = \frac{(k - 1)(7k - 6)}{2}$ (`15, 33, 58, 90, 129, 175` for $k = 3..8$, all exact integers strictly $> \Delta_3^{\mathrm{raw}}(k)$). Exact.
- **Step 7 (`lines 295–304`):**
  - Every component of $\overline{G[U]}$ has size $\le k - 1 \implies d_x \ge k \implies d_x + d_y \ge 2k = |U| + 1 \implies$ Ore (1963) Hamiltonian-connected.
  - Crude $|S_u \cap S_v| \ge \Delta - 2k^2 + 5 \ge \frac{3k^2 - 13k + 16}{2}$ (`2, 6, 13, 23, 36, 52` for $k = 3..8$); tight $m_G \le (k - 1)(k - 2) \implies |S_u \cap S_v| \ge \Delta - k^2 + 4 \ge \frac{5k^2 - 13k + 14}{2}$ (`10, 21, 37, 58, 84, 115` for $k = 3..8$). Every single entry of the table at `lines 284–291` is **100% exact**.
- **§2.6 Folded Stability & Uniqueness Corollary (`lines 81–84, 348–365`):**
  - For $\Delta \ge \Delta_0^{\mathrm{quad}}(k) + 1$ and $\delta \le \Delta - \Delta_0^{\mathrm{quad}}(k) - 1$: threshold $|E(H)| \ge (2k - 2)\Delta + C_k$ with $C_k = \frac{3k^2 - 7k + 6}{2} \in \mathbb{Z}_{\ge 6}$ (`6, 13, 23, 36, 52, 71` for $k = 3..8$).
  - Step 3: $d = 1$ gives $3 < C_k$; $d = t + 1 \in [2, 2k - 1]$ needs $\Delta > 2t + 5 - \frac{C_k - 3}{t}$, strictly increasing in $t$, peaking at $\frac{13k^2 - 5k - 4}{4(k - 1)} < \Delta_0^{\mathrm{quad}}(k) + 1$ (`12.25 < 16`, `15.33 < 34`, `18.50 < 59`, `21.70 < 91`, `24.92 < 130`, `28.14 < 176` for $k = 3..8$).
  - Step 6B shifted by $-(\delta + 1)$: $|\bigcap_{v \in V(T)} S_v| \ge k + (\Delta - \Delta_0^{\mathrm{quad}}(k) - 1 - \delta) \ge k$ (correctly fixing the critique's `k + 1` slip!).
  - Step 7: $|S_u \cap S_v| \ge \Delta - \delta - (k^2 - 3) \ge \Delta_0^{\mathrm{quad}}(k) + 1 - (k^2 - 3) = \frac{5k^2 - 13k + 14}{2} \ge 10 \ge 1$.
  - $m_G = 0 \implies G[U] = K_{2k-1} \implies$ no $w \in I$ sees 2 vertices of $U \implies H \subseteq H_{k, \Delta}$ (up to isolated vertices in ambient $V$); equality $\delta = 0$ forces $m_{\mathrm{ex}} = e = 0 \implies H \cong H_{k, \Delta}$ uniquely.
  - Concrete finite-set stress-test (`/tmp/outv/check_v2_adversarial.py` §4): `4,000` trials covering both Theorem 1B ($\delta = -1$) and §2.6 stability ($\delta \in \{0, 1, 2, 5\}$), `0` failures. **100% SOUND.**

### 2.3 $k = 3$ Audited $\Delta_0(3) = 11$ (`lines 308–344`) and Candidate $\Delta_0(3) = 9$ Lemmas R1–R4 (`lines 377–430`)
- **Audited $\Delta_0(3) = 11$:**
  - $|U| = 5$: Independently re-enumerated all 34 canonical 5-vertex graphs (`/tmp/outv/check_v2_adversarial.py` §1): `M1_safe` has `0` survivors at $\Delta = 12$ and exactly `1` canonical survivor at $\Delta = 11$ ($K_4 \sqcup \{4\}$, $e = (0,1,1,1,0)$, `4` labeled tuples), killed for $\Delta \ge 6$ by $P_3$-in-$K_4$.
  - $|U| \le 3$ KST: Independently recomputed $2\binom{n}{3} = (20, 70, 168, 330)$ and $h(t) = (0, 3, 10, 17, 26, 36)$, verified superadditivity over all integer partitions of $s \le 5$ (max nontrivial split at $s = 5$ is `29`), yielding thresholds `(10, 9, 9, 10)` for $|U| = (3, 2, 1, 0)$.
  - $|U| = 4$: L32b $r_x^{C_0}$-safe identities verified algebraically and over `2,000` random concrete graphs (`0` failures); Subcase A ($\Delta \ge 8$) and Subcase B ($\Delta \ge 10$) verified exact. Combined $\max(11, 11, 10, 9, 9, 10) = \mathbf{11}$.
- **Candidate $\Delta_0(3) = 9$ (Lemmas R1–R4 + F12 refinements):**
  - **Lemma R1 (`P3_weak`, `lines 381–392`):** 3-line proof sound. Exhaustive 34-graph check confirms exact match: `M1_p3weak` gives `0` survivors at $\Delta \ge 10$ and only $K_4 \sqcup \{4\}, e = (0,1,1,1,0)$ at $\Delta = 9$; `M2_p3weak` gives `0` survivors at $\Delta \ge 7$ and exact `3` canonical survivors at $\Delta = 6$ (`g5`: $K_3 \sqcup 2K_1$, $e=(2,2,2,0,0)$; `g9`: $P_3 \sqcup K_2$, $e=(0,3,3,0,0)$; `g13`: $(K_4 - e) \sqcup K_1$, $e=(0,0,0,0,4)$). All three analytical W7 closures (`lines 389–391`) were re-checked line-by-line for vertex distinctness, strong-clique deductions, and arbitrary $r_x^I \ge 0$: **all 3 are 100% sound**, eliminating $|U| = 5$ at $k = 3$ for all $\Delta \ge 6$.
  - **Lemma R2 ($K_3$-killer + $|E(C_0)| \le 2$, `lines 394–402`):** Claims A–D (including `line 397`'s both-$q, r$ clarification, `line 398`'s uniform cycle, and `line 399`'s sharpened $|N_H(w) \cap C_0| \le |N_G(w) \cap C_0| \le 2$ via $u_1 - u_2 - q' - w - r' - p' - u_1$) and edge count $\max(2\Delta + 10, \Delta + 18, 25) \le 5\Delta - 10$ for all $\Delta \ge 7$ are **100% sound**. Exhaustive $|E(C_0)| \le 2$ check (`/tmp/outv/check_v2_adversarial.py` §2 & `check_v2_details.py`) confirms `0` survivors for all $\Delta \ge 8$, and at $\Delta = 7$ exact `9,460` labeled / `1,518` (11-canonical-graph unquotiented) / `521` (full `Aut(G[U])`-quotiented) survivors — exact match to `lines 402, 429`. **Bonus simplification discovered for L37:** replacing `|S_mid^0| <= Δ - d_mid - c_mid` by the monotone-safe upper bound `|S_mid^0| <= Δ - d_mid` makes the entire L37 test predicate provably monotone non-increasing in every $c_i$, collapsing L37 at $\Delta = 8$ to **just 36 canonical `(G[U], e)` checks** at $c = c_{\max}$ (`0` survivors)! (Warning for Lean: without dropping `-c_mid`, setting $c = c_{\max}$ is NOT algebraically monotone on individual `P3_weak` triples; see Section 4.)
  - **Lemma R3 (`lines 404–408`):** Exhaustive check of all 34 5-vertex graphs confirms $\{K_5, K_5 - e, K_5 - 2K_2\}$ are the **exact** 3 graphs with $|E| \ge 8$ that are Hamiltonian-connected with $\alpha \le 2$, and the remaining 5 graphs with $7$–$8$ edges are $K_5 - P_3$ (1 graph of 8 edges) + 4 graphs of 7 edges. Consequence $\Delta \ge 5$ (`line 407`) verified exact ($m_G \le 2 \implies e \le 1 \implies$ zero-slack non-edge with $|S_u \cap S_v| \ge \Delta - 4 \ge 1$ for $\Delta \ge 5$, contradicting $S_u \cap S_v = \emptyset$); $|U| = 3$ closes at $3\Delta + 8 \le 5\Delta - 10 \iff \Delta \ge 9$. **100% SOUND.**
  - **Lemma R4 (`lines 410–421`):**
    - Connected $P_5$-free claim (`line 414`): any connected $P_5$-free graph on $m \ge 5$ vertices cannot contain $C_{\ge 4}$ (connectedness adds a vertex to $C_4$ giving $P_5$, and $C_{\ge 5}$ contains $P_5$) and cannot contain two triangles (sharing an edge gives $C_4$; sharing a vertex gives butterfly $\supseteq P_5$; vertex-disjoint connected by a path gives $\ge P_6 \supseteq P_5$), hence is a tree or unicyclic with $\le m < \frac{3}{2}m$ edges; and $m \le 4$ has $\binom{m}{2} \le \frac{3}{2}m$. Exhaustively confirmed in `/tmp/outv/check_v2.py` §5 on all `95` connected $P_5$-free graphs on $m = 5$ (`max |E| = 5`) and all `276` on $m = 6$ (`max |E| = 6`).
    - Exact DP for $d = 7, 8, 9, 10$ (`/tmp/outv/check_v2.py` §2): `33, 31, 31, 25` — exact match to `lines 416–419`.
    - Multi-component superadditivity of $h' = (0, 3, 10, 17, 26, 33)$ over all partitions of $5$ (`line 420`): max nontrivial split is $h(4) + h(1) = 29 \le 33$ ($h(3) + h(2) = 27 \le 33$). **100% SOUND.**

---

## Section 3: Verification of the $F_{k, a, \Delta}$ Family Against `CANDIDATE_F.md` and Audit of Section 6 (Bolder Targets)

### 3.1 Cross-Check of $F_{k, a, \Delta}$ (`v2 lines 103–112, 456, 579–588, 666`) vs. `STRC6/ffam/CANDIDATE_F.md`
Every parameter, edge formula, cycle bound, path bound, strong-clique property, and Tutte–Berge barrier size of $F_{k, a, \Delta}$ ($k \ge 3$, $1 \le a \le k - 1$, $w = 2k - 2a \ge 2$, $|X| = \Delta - w$, $p = \Delta - (2k - a - 1)$ pendant leaves per vertex of $W$, $\Delta \ge 2k - 2$) was independently verified by hand and Python (`/tmp/outv/check_v2.py` §6):

1. **Exact consistency with [CANDIDATE_F.md](file:///workspace/research/STRC6/ffam/CANDIDATE_F.md) and [check_F.out](file:///workspace/research/STRC6/ffam/check_F.out):**
   - At $a = k - 1, \Delta = 2k - 2$: $w = 2$, $|X| = 2k - 4$, $p = k - 2$, $|V| = 5k - 7$, $|E| = \omega'_2 = 2k^2 - 2k - 1 = (2k - 1)(k - 1) + (k - 2)$.
   - Exact numbers match `check_F.out` verbatim:
     - $k = 3, \Delta = 4$: $|V| = 8, |E| = 11$ (conj `10`, $G_3 = 11$, beats conj by `+1`, longest cycle `5 < 6`);
     - $k = 4, \Delta = 6$: $|V| = 13, |E| = 23$ (conj `21`, $G_4 = 22$, beats conj by `+2`, longest cycle `7 < 8`);
     - $k = 5, \Delta = 8$: $|V| = 18, |E| = 39$ (conj `36`, $G_5 = 37$, beats conj by `+3`, longest cycle `9 < 10`);
     - $k = 6, \Delta = 10$: $|V| = 23, |E| = 59$ (conj `55`, $G_6 = 56$, beats conj by `+4`, longest cycle `11 < 12`);
     - $k = 7, \Delta = 12$: $|V| = 28, |E| = 83$ (conj `78`, $G_7 = 79$, beats conj by `+5`, structure check only).
   - **Minor attribution note (`V5`):** `CANDIDATE_F.md` checks only $a = k - 1, \Delta = 2k - 2$ (cycles brute-forced for $k = 3..6$, structure only at $k = 7$, and does not run a longest-path search). While `line 549` states this nuance accurately, `lines 105, 586` should briefly note `(cycles brute-forced k = 3..6, structure at k = 7)` for complete precision.
2. **Independent proof & Python check of the full 2-parameter family $F_{k, a, \Delta}$ (`1 \le a \le k - 1, \Delta \ge 2k - 2`):**
   - $a = 1$ recovers $H_{k, \Delta}$ ($A \cup W = K_{2k-1}$, $|X| = p = \Delta - (2k - 2)$ leaves on every vertex); $a = 2$ recovers $G_k^{(\Delta - (2k - 2))}$.
   - Exact degrees: $\deg(u) = \Delta$ for $u \in A \cup W$; $\deg(x) = a \le k - 1 < \Delta$ for $x \in X$; $\deg(\ell) = 1$ for $\ell \in L$.
   - Exact edge count: $a\Delta + \binom{2k-2a}{2} + (2k - 2a)(\Delta - 2k + a + 1) = (2k - a)\Delta - (k - a)(2k - 1) = (2k^2 - 3k + a) + (2k - a)(\Delta - (2k - 2))$, with difference $(2k - 1)(\Delta - k + 1) - |E(F_{k, a, \Delta})| = (a - 1)(\Delta - (2k - 1))$. Exact match to `lines 106, 111`.
   - Strong-cliquehood: every edge touches $A \cup W$; $W$ is a clique complete to $A$; any two edges incident to $A$ have their other endpoints in $W \cup X$, to which every vertex of $A$ is completely joined. Hence all edges lie in one strong clique.
   - **$C_{\ge 2k}$-freeness (general $a$):** Leaves lie on no cycle. For a cycle $C$ meeting both $A$ and $W$ ($a' = |V(C) \cap A| \le a$, $w' = |V(C) \cap W| \le w$, $x' = |V(C) \cap X|$), at least $2$ edges of $C$ cross between $A$ and $W$, leaving $2x' \le 2a' - 2 \implies x' \le a' - 1$, so $|V(C)| \le 2a' + w' - 1 \le 2a + w - 1 = 2k - 1 < 2k$. Cycles inside $A \cup X$ have length $\le 2a \le 2k - 2$; cycles inside $W$ have length $\le w \le 2k - 2$.
   - **$P_{2k + 2}$-freeness (general $a$):** For any path $P$ meeting both $A$ and $W$ with $c_X$ endpoints in $X$ and $c_L$ endpoints in $L$ ($c_X + c_L \le 2$) and $m_{AW} \ge 1$ edges between $A$ and $W$: $2x' - c_X + m_{AW} \le 2a'$. Checking $c_L = 0$ ($x' \le a' \implies |V(P)| \le 2k$), $c_L = 1$ ($c_X \le 1, m_{AW} \ge 1 \implies x' \le a' \implies |V(P)| \le 2k + 1$), and $c_L = 2$ ($c_X = 0, m_{AW} \ge 2 \implies x' \le a' - 1 \implies |V(P)| \le 2k + 1$) proves $|V(P)| \le 2k + 1 < 2k + 2$ for every $a, \Delta$. Verified by exact DFS in `/tmp/outv/check_v2.py` §6 (`k = 3, 4`).
   - **$\Delta = 2k - 1$ non-isomorphism & Barrier G3 (`lines 112, 456`):** At $\Delta = 2k - 1$, the set of degree-$\Delta$ vertices is exactly $A \cup W$ of size $2k - a \in \{k + 1, \dots, 2k - 1\}$ (all $k - 1$ pairwise distinct, so pairwise non-isomorphic). Moreover, $|X| = 2a - 1 \ge a$ and $p = a \ge 1$, so $A \cup W$ matches into $X \cup L$ to give $\mu(F_{k, a, 2k-1}) = 2k - a$, making $U = A \cup W$ an exact Tutte–Berge barrier of size $2k - a \in \{k + 1, \dots, 2k - 1\}$ (confirming `line 456`'s parenthetical!).

### 3.2 Adversarial Audit of Section 6 (Bolder Targets, New Ranks #1–#6 & §6.1)
- **[MAJOR V1] False North Star "full repaired boundary $\Delta \ge \ell - 3$" in Stronger Target S1 (`line 560`, affecting `lines 562–563`):**
  - `line 560` sets the North Star repaired boundaries as *"$\Delta \ge 2k - 1$ (resp. $\Delta \ge \ell - 3$)"* for S1(2) ($P_\ell$-free, $\ell \ge 5$, $\omega'_2(G) \le (\ell - 3)\Delta - \binom{\ell - 3}{2}$) and S1(3) ($\{C_{\ell - 1}, C_\ell, C_{\ell + 1}\}$-free, $\ell \ge 5$, $\omega'_2(G) \le (\ell - 2)\Delta - \binom{\ell - 2}{2}$).
  - **Explicit counterexamples (independently verified in `/tmp/outv/check_v2.py` §7):**
    1. **For $P_\ell$-free (`line 562`), EVERY $\ell \ge 5$ fails at $\Delta = \ell - 2 > \ell - 3$:** The complete graph **$K_{\ell - 1}$** has $\ell - 1 < \ell$ vertices (hence is **$P_\ell$-free**!), $\Delta(K_{\ell - 1}) = \ell - 2$, and
       $$\omega'_2(K_{\ell - 1}) = \binom{\ell - 1}{2} = \frac{\ell^2 - 3\ell + 2}{2} = \left[(\ell - 3)(\ell - 2) - \binom{\ell - 3}{2}\right] + 1,$$
       beating S1(2) by **$+1$** for every $\ell \ge 5$ (e.g., $\ell = 5, \Delta = 3 \implies K_4$ gives `6 > 5`; $\ell = 6, \Delta = 4 \implies K_5$ gives `10 > 9`; $\ell = 8, \Delta = 6 \implies K_7$ gives `21 > 20`). In addition, at $\ell = 5, \Delta = 2 = \ell - 3$, **$C_4$** is $P_5$-free with $\omega'_2(C_4) = 4 > 3$. Thus the true repaired boundary for $P_\ell$-free **cannot start below $\Delta \ge \ell - 1$** (matching the exact threshold where CvBKP Thm. 20(i)'s $|V(H)| = \ell - 1$ branch gives $\binom{\ell - 1}{2} \le (\ell - 3)\Delta - \binom{\ell - 3}{2}$!). *(Side check in `check_v2_extra.py` §4: for $\ell = 5, \Delta = 4 = \ell - 1$, $P_5$-free indeed satisfies $\omega'_2 \le 7 = 2(4) - 1$ via connected $P_5$-free structure.)*
    2. **For $\{C_{\ell - 1}, C_\ell, C_{\ell + 1}\}$-free (`line 563`), EVERY odd $\ell = 2k + 1 \ge 7$ fails at $\Delta = \ell - 3 = 2k - 2$:** $F_{k, k-1, 2k-2}$ is $C_{\ge 2k}$-free (hence $\{C_{\ell - 1}, C_\ell, C_{\ell + 1}\}$-free) and beats $(\ell - 2)\Delta - \binom{\ell - 2}{2}$ by $+(k - 2) = (\ell - 5)/2 \ge 1$. So S1(3)'s repaired boundary cannot start below **$\Delta \ge \ell - 2$**.
  - **Check of CvBKP Thm. 20(i)–(ii) & the $P_\ell$-free $O(\ell^2)$ sketch (`line 565`):**
    - Verified directly against [strongclique_subm.tex:565–642](file:///workspace/research/STRC6/sources/1903.06087/strongclique_subm.tex#L565-L642): Theorem 20(i) ($P_{\kappa + 1}$-free, $\ell = \kappa + 1$) indeed yields a greedy path cover $U = V(W_I)$ of size $\le \ell - 3$ with at most one uncovered edge $x_1 y_I$, which at $|U| = \ell - 3$ forces $|V(H)| = \ell - 1$ (requiring $\Delta \ge \ell - 1$!); Theorem 20(ii) yields $|U| \le \ell - 2$ with $x_1 y_I \notin E(H)$ at $|U| = \ell - 2$.
    - Verified the compressed Step 6–7 closing for $P_\ell$-free (`line 565`): forbidding $K_{\lfloor \ell/2 \rfloor, \lceil \ell/2 \rceil} \supseteq P_\ell$ gives $\bar{d}_x \le \lfloor \ell/2 \rfloor - 2 \implies d_x \ge \lceil \ell/2 \rceil - 2 \ge \frac{|U| - 1}{2}$, so Dirac on $G[U] \vee K_1$ yields a Hamiltonian path $v_1 - \dots - v_n$ ($n = \ell - 3$). If $v_1 v_n \notin E(G[U])$, take $w_2 \in S_{v_1} \cap S_{v_n}$, $w_1 \in S_{v_2} \setminus \{w_2\}$, $w_3 \in S_{v_1} \setminus \{w_1, w_2\}$ for $P_\ell = w_1 - v_2 - \dots - v_n - w_2 - v_1 - w_3$; if $v_1 v_n \in E(G[U])$, rotate the resulting Hamiltonian cycle to any non-edge $v_1 v_j$ ($3 \le j \le n - 1$, $m_G \ge 1$) and take $w_2 \in S_{v_1} \cap S_{v_j}$, $w_1 \in S_{v_2} \setminus \{w_2\}$, $w_3 \in S_{v_{j+1}} \setminus \{w_1, w_2\}$ for $P_\ell = w_1 - v_2 - \dots - v_j - w_2 - v_1 - v_n - \dots - v_{j+1} - w_3$. Thus the **$O(\ell^2)$ large-$\Delta$ proof sketch itself IS sound** — only the North Star boundary `Δ ≥ ℓ - 3` at `line 560` is false!
- **Rank #5 (Asymmetric Bipartite $C_{2k}$-Free, `lines 599–606`):** Verified the fixed construction ($K_{k-1, \Delta_A}$ with $k - 1$ vertices in $A$ + $\Delta_B - (k - 1)$ pendants at $b_0 \in B$) in `/tmp/outv/check_v2_extra.py` §3 across $k = 3, 4, 5$ and multiple $(\Delta_A, \Delta_B)$: exact degrees $\Delta_A, \Delta_B$, exact edge count $(k - 1)\Delta_A + \Delta_B - (k - 1)$, $C_{2k}$-free, single strong clique. **FIXED & SOUND.**
- **§6.1 Top-Target First Step (`lines 617–633`):** Verified Markov bound (`|B| < m_G / (4k)` removes `< (2k-2)/(4k) m_G < m_G / 2` edges from $\overline{G[U]}$, so $|E(F)| > \frac{1}{2} m_G$ holds unconditionally!), Step 5 common-neighbor margin (`Δ ≥ 8k ⟹ |S_u ∩ S_v| ≥ Δ - 7k + 5 ≥ k + 5 ≥ k`), and all three `(P3)` types (`5+1`, `4+2`, `3+3` closing $C_8$). **SOUND.**

---

## Section 4: Audit of the Lean 4 Lemma Table (`lines 461–531`: L1–L40 + L28b, L32b)

Every row of Parts A–D was checked for mathematical accuracy, dependency DAG soundness, Mathlib availability (incorporating the brief's pinned-Mathlib note), and LOC consistency:

### 4.1 Part A (`L1–L17`, `lines 469–485`)
Matches [cckp43/PLAN.md](file:///workspace/research/STRC6/cckp43/PLAN.md) cleanly (`L7` updated to `~100 LOC`, `L16` includes `cckp_lemma43_fin`, sum `= 1,925` LOC matching `lines 527, 642`). No defects.

### 4.2 Parts B–D (`L18–L40` + `L28b, L32b`, `lines 491–530`)
- **Pinned Mathlib check on `L19` (`line 492`) and `W4` (`line 543`) [MINOR V2]:**
  - Pinned Mathlib **has `SimpleGraph.tutte`** (Tutte's 1-factor theorem), **but has no `matchingNumber` and no Tutte–Berge theorem**.
  - Consequently, `L19` lands in v2's `Medium–Hard (~200–350 LOC)` branch (realistically `~250–400 LOC`), NOT the `600–1,000 LOC` from-scratch branch.
  - However, `L19` (`line 492`) omits two essential internal pieces that the $(q - 2)$-apex reduction depends on to convert Tutte's `o(H - U) ≥ |U| + |V| - 2μ(H)` into exact equality (and to discharge $q = 1$ at `line 165`): (1) defining `matchingNumber H : ℕ` with `exists_max_matching`, and (2) proving the easy Tutte–Berge upper bound `o(H - U) - |U| ≤ |V| - 2 * matchingNumber H` (equivalently `matchingNumber H ≤ |U| + ∑ t_C`). Both should be listed explicitly in `L19`.
- **Parameterization & dependency cleanups [MINOR V3]:**
  1. **`L25` & `L28b` (`lines 498, 502`):** `L25` assumes $e \le m_G - 1$ ($\delta = -1$), whereas `L28b` (folded Corollary 1B′) requires the $\delta$-shifted Step 6B bound $e \le m_G + \delta$. Parameterize `L25` over an arbitrary integer `he : (e : ℤ) ≤ m_G + δ` so `L28` (`δ = -1`) and `L28b` (`δ ≤ Δ - Δ_0^{quad} - 1`) both call `L25` directly without duplicating Step 6B. Also remove `L21` from `L28b`'s `Depends On` (since `L21` only proves the $\delta = -1$ Step 3 threshold; `L28b` uses `L20` directly for §2.6 Step 3).
  2. **`L30` (`line 509`):** `Depends On: L22, L23, L26` omits `L4` if `L30` itself closes the $C_6$ in the $\Delta(\overline{G[U]}) \le 1$ branch (or clarify that `L30` outputs the pure trichotomy and `L34` closes $C_6$ via `L4, L26`).
  3. **`L35` (`line 520`):** Claims `~50 LOC + algebraic check` and omits `L31` from `Depends On`. Because raw `Fin 5` reflection has the exact same `205,184` labeled tuples as `L30` (Finding F6), clarify that `~50 LOC` is for `k3_P3_weak_C6` itself, while the 34-graph $\Delta \ge 9$ classification requires either adapting `L30`'s algebraic hand proof (`~150–250 LOC`) or full `Aut`-quotiented canonical reflection (`2,698` tuples, verified in `/tmp/outv/check_v2_extra.py` §2), and `M2_p3weak` + 3-tuple bridge closure ($\Delta \ge 6$) is optional for $\Delta_0(3) = 9$.
- **LOC sum discrepancies & L37 monotone-safe simplification [MINOR V4]:**
  1. Summing v2's own table estimates (`/tmp/outv/check_v2_extra.py` §1) gives:
     - **Milestone 1** (`L18–L20, L22–L23, L26, L30–L34` incl. `L32b`, excl. unused `L21`): **`1,290–1,540` LOC** (`1,340–1,590` with `L21`), vs. `line 528`'s `~1,000–1,350` LOC.
     - **Milestone 2** (`L21, L24, L25, L27, L28, L28b, L29`): **`750–930` LOC** (`700–880` without `L21`), vs. `line 529`'s `+~650–850` LOC.
     - **Milestone 1b** (`L35–L40`): **`700–830` LOC BEFORE `L35`'s algebraic check** (`~850–1,100` LOC with it), vs. `line 530`'s `+~600–750` LOC.
  2. **Monotone-safe $c = c_{\max}$ pruning for `L37` (`lines 522, 544`):** Note a subtle Lean pitfall: with the exact bound $|S_{\mathrm{mid}}^0| \le \Delta - d_{\mathrm{mid}} - c_{\mathrm{mid}}$, `P3_weak`'s triple-intersection lower bound is **not** algebraically monotone in $c_{\mathrm{mid}}$ (raising $c_{\mathrm{mid}}$ can increase `tri` when $f(\mathrm{mid}) \le \min(f(a), f(b))$), so $c$-pruning cannot naively set $c = c_{\max}$. Weakening ONLY that single term to the valid bound $|S_{\mathrm{mid}}^0| \le \Delta - d_{\mathrm{mid}}$ restores strict monotonicity in every $c_i$ AND still kills **100% of $\Delta \ge 8$ cases** in just **36 canonical `(G[U], e)` checks** (`0` survivors, `/tmp/outv/check_v2_details.py`)!

---

## Section 5: Summary of Bounded Adversarial Python Checks (`/tmp/outv/`)

All scripts ran strictly through `/workspace/research/STRC6/run_low_d5.sh` (`need <= 250`, `< 5 s` each, rc `0`):

| Script | Scope & Adversarial Target | Outcome |
|---|---|---|
| `/tmp/outv/check_v2.py` (`need 250`) | All general-$k$ formulas ($k = 3..8$), §2.6 stability peak & Step 7, $k = 3$ Step 3 raw / KST / R4 DP / superadditivity, F6 exact tuple counts (`205,184`, `56,320`, `61,191`), Tutte–Berge $(q - 2)$-apex & isolated-vertex non-membership (`308` graphs, $q = 0..9$), exhaustive connected $P_5$-free graphs on $m = 5, 6$ (`95`, `276`), full $F_{k, a, \Delta}$ family (cycles & paths), and counterexamples to S1 (`K_{\ell - 1}`, `C_4`, `F_{k, k-1, 2k-2}`). | **PASS** on all core outline claims; **DISPROVED** S1's `Δ ≥ ℓ - 3` boundary (`V1`). |
| `/tmp/outv/check_v2_adversarial.py` (`need 250`) | Exhaustive 34-graph $|U| = 5$ (`M1_safe`, `M1_p3weak`, `M2_p3weak`), exhaustive 11-canonical / 64-labeled $|U| = 4, |E(C_0)| \le 2$ (`L37`), exhaustive 5-vertex graphs with $|E| \ge 7$ (`R3`), `4,000` concrete finite-set trials of Step 6B & §2.6 stability with nonzero $r_x^I$, and `2,000` concrete graph trials of `L32b` $r_x^{C_0}$ accounting. | **0 failures** across all `6,000` concrete trials; exact match on all survivor counts. |
| `/tmp/outv/check_v2_details.py` (`need 200`) | SHA-256 of `LARGE_DELTA_OUTLINE_v2.md`, `1,518` vs `521` L37 $\Delta = 7$ survivor accounting, monotone-safe `drop_cmid` $c = c_{\max}$ pruning test for `L37` at $\Delta = 8$. | Verified `1,518` (11-canonical unquotiented); discovered **36-check monotone-safe L37 reduction** (`0` survivors at $\Delta = 8$). |
| `/tmp/outv/check_v2_extra.py` (`need 250`) | Exact Lean milestone LOC sums (`lines 527–530`), canonical `Fin 5` `(34 graphs, e)` counts (`9,422` unquotiented / `2,698` `Aut`-quotiented), Rank #5 fixed asymmetric bipartite construction, and odd-$\ell$ $P_\ell$-free checks. | Confirmed LOC undercount (`V4`) and verified Rank #5 fixed construction (`0` failures). |

---

## Section 6: Consolidated Findings Register & Final Verdict

- **Core Proof Outline Assessment (Sections 1–5 & 7):** **100% mathematically sound with ZERO BLOCKING and ZERO MAJOR defects.** All 6 MAJOR (`F2, F4, F5, F6, F10, F11`) and 6 MINOR (`F1, F3, F7, F8, F9, F12`) critique findings were verified applied (including v2's two valid arithmetic corrections to the critique's prose: `205,184` in F6 and $|\bigcap S_v| \ge k$ in F11(a)), with zero regressions in Steps 1–7, Tutte–Berge, $\Delta_0(3) = 11$, candidate $\Delta_0(3) = 9$ (R1–R4 + W7 closure), $\Delta_0^{\mathrm{quad}}(k)$, §2.6 stability/uniqueness, or the $F_{k, a, \Delta}$ family.
- **Remaining Findings on v2:** **0 BLOCKING**, **1 MAJOR (`V1`, strictly inside Section 6 Bolder Target #1 / S1)**, **4 MINOR (`V2–V5`)**.

| ID | Severity | Location in `LARGE_DELTA_OUTLINE_v2.md` | Summary of Finding | Concrete Fix |
|---|---|---|---|---|
| **V1** | **MAJOR** | `line 560` *(affecting `lines 562–563, 565`)* | **False North Star repaired boundary `Δ ≥ ℓ - 3` in Stronger Target S1:** (1) For $P_\ell$-free (`line 562`), **$K_{\ell - 1}$** is $P_\ell$-free with $\Delta = \ell - 2 > \ell - 3$ and $\omega'_2(K_{\ell - 1}) = \binom{\ell - 1}{2} = (\ell - 3)\Delta - \binom{\ell - 3}{2} + 1$, beating the bound by $+1$ for **every $\ell \ge 5$** (and $C_4$ beats it at $\ell = 5, \Delta = 2 = \ell - 3$). (2) For $\{C_{\ell - 1}, C_\ell, C_{\ell + 1}\}$-free (`line 563`), $F_{k, k-1, 2k-2}$ beats $(\ell - 2)\Delta - \binom{\ell - 2}{2}$ by $+(\ell - 5)/2 \ge 1$ at $\Delta = \ell - 3 = 2k - 2$ for every odd $\ell = 2k + 1 \ge 7$. *(Note: S1's $O(\ell^2)$ and $C\ell$ large-$\Delta$ tiers remain sound!)* | Change `line 560` to $\Delta \ge 2k - 1$ for $C_{2k}$-free, **$\Delta \ge \ell - 1$** for $P_\ell$-free (noting $K_{\ell - 1}$ beats the bound by $+1$ at $\Delta = \ell - 2$), and **$\Delta \ge \ell - 2$** for $\{C_{\ell - 1}, C_\ell, C_{\ell + 1}\}$-free. Note at `line 565` that the $|V(H)| = \ell - 1$ branch gives $\binom{\ell - 1}{2} \le (\ell - 3)\Delta - \binom{\ell - 3}{2} \iff \Delta \ge \ell - 1$, and briefly spell out the 2-case Dirac path/cycle closing to $P_\ell$. |
| **V2** | **MINOR** | `lines 492, 543` (`L19`, `W4`) | **Incomplete L19 internal decomposition vs. pinned Mathlib:** Pinned Mathlib has `SimpleGraph.tutte` (putting L19 in the shorter branch) but lacks `matchingNumber` and Tutte–Berge. `L19` omits explicitly listing (i) `matchingNumber H` + `exists_max_matching` and (ii) the easy Tutte–Berge upper bound `o(H - U) - |U| ≤ |V| - 2μ(H)` (required by both $q = 1$ and $q \ge 2$ to get equality). | Add `matchingNumber` definition + easy upper bound explicitly to `L19` (`~250–400 LOC` on top of Mathlib's `SimpleGraph.tutte`), and update `W4` once the Lean planner confirms the `SimpleGraph.tutte` signature. |
| **V3** | **MINOR** | `lines 498, 502, 509, 520` (`L25, L28b, L30, L35`) | **Lean table parameterization & dependency polishes:** (a) `L25` hardcodes $e \le m_G - 1$ whereas `L28b` needs $e \le m_G + \delta$; `L28b` also lists unused `L21` (needs `L20` directly for §2.6 Step 3); (b) `L30` omits `L4` if it closes $C_6$ in $\Delta(\overline{G[U]}) \le 1$; (c) `L35` omits `L31` and leaves the `34`-graph algebraic check (`~150–250 LOC` or `2,698` `Aut`-quotiented tuples) unbudgeted next to `~50 LOC`. | Parameterize `L25` by `he : (e : ℤ) ≤ m_G + δ`; drop `L21` from `L28b`; add `L4` to `L30` (or clarify trichotomy-only output); separate `L35`'s `~50 LOC` `P3_weak` lemma from its `34`-graph $\Delta \ge 9$ algebraic/symmetry-reduced proof (and add `L31`). |
| **V4** | **MINOR** | `lines 522, 528–530, 544` (`L37`, LOC totals, `W5`) | **Milestone LOC sums undercount v2's own table & L37 monotonicity note:** Summing v2's own rows gives `1,290–1,540` LOC for Milestone 1 (`line 528` says `1,000–1,350`), `750–930` for Milestone 2 (`line 529` says `650–850`), and `700–830` BEFORE `L35`'s algebraic check for Milestone 1b (`line 530` says `600–750`). Also in `L37`, raw `|S_mid^0| ≤ Δ - d_mid - c_mid` is not monotone in $c_{\mathrm{mid}}$. | Reconcile the 3 milestone totals in `lines 528–530` with the table rows; note in `L37`/`W5` that weakening only `|S_mid^0| ≤ Δ - d_mid` makes all 4 predicates monotone in $c_i$ and collapses `L37` at $\Delta = 8$ to **36 checks** at $c = c_{\max}$ (`0` survivors). |
| **V5** | **MINOR** | `lines 96, 105, 586` | **Two tiny precision polishes:** (a) `line 96`'s parenthetical (*"$\deg_G(v) \le \Delta$ is only invoked for $v \in U$"*) holds for Steps 1–7, whereas candidate Lemma R3 (`line 407`) applies Step 4–5 to $U' = V(C_0) \subseteq V(H) \setminus U$; (b) `lines 105, 586` cite `CANDIDATE_F.md` for `k = 3..7` without repeating `line 549`'s exact qualifier (`cycles brute-forced k = 3..6, structure at k = 7`, testing $a = k - 1, \Delta = 2k - 2$). | Add "(in Steps 1–7)" at `line 96`, and align `lines 105, 586` with `line 549`'s exact scope of `CANDIDATE_F.md`. |

---

Verdict: NEEDS-CHANGES
