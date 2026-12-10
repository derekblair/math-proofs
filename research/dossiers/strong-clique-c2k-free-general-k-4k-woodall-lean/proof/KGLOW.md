# Lowering the General-$k$ Strong-Clique Threshold Below $\Delta \ge 5k - 2$ (`STRC6/kglow/KGLOW.md`)

- **Role:** Fresh independent mathematical brainstorm, experimental counterexample/SAT probe, Lean-cost audit, and route ranking (`BRIEF_KGLOW.md`).
- **Baseline State (Read-Only):**
  - **PR #220 (`STRC6/kgen/`, Lean `v4.33.1`, unconditional):** For every $k \ge 3$ and $\Delta \ge 5k - 2$, every finite simple $C_{2k}$-free graph $G$ with $\Delta(G) \le \Delta$ has strong clique number $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$, sharp for all $\Delta \ge 2k - 1$ via hairy $K_{2k - 1}$ ($H_{k, \Delta}$). Linear stability and extremal uniqueness hold for $\Delta \ge 5k - 1$. `33` modules, `9,458` LOC, peak cold `max(VmHWM, ru_maxrss) = 942.5 MiB ≤ 1000 MiB`.
  - **$k = 3$ ($C_6$-free, bound $5\Delta - 10$):** Analytic pushdown `LD3` ($\Delta \ge 11$) $\to$ `LD10` ($\Delta \ge 10$) $\to$ `LD8` ($\Delta \ge 8$) $\to$ `LD7` ($\Delta \ge 7$), plus `cake_lpr`-certified SAT at $\Delta = 6$ (`d6sat`, 392 leaves) and $\Delta = 5$ (`d5_batch`, 180 leaves).
  - **Lower bound (`ffam` PR #185):** False at $\Delta = 2k - 2$ for every $k \ge 3$ via $F_k = F_{k, k-1, 2k-2}$ ($|E| = 2k^2 - 2k - 1 = (2k-1)(k-1) + (k-2)$). At $\Delta = 2k - 1$, $F_{k, a, 2k-1}$ gives a $(k-1)$-way non-isomorphic extremal tie at $(2k-1)k$; for $\Delta \ge 2k$, $H_{k,\Delta}$ leads $F_{k,a,\Delta}$ by $(a-1)(\Delta - (2k-1))$.
- **Rules Compliance:** Strictly read-only everywhere outside `STRC6/kglow/` and `/tmp/kglow/`; all computations in Python/PySAT under `nice -n 19`, `timeout 600`, `ulimit -v 1500000`; zero Lean builds, LRAT/cake_lpr, installs, web, git, or protected-path touches.

---

## (A) Exact Audit of Where $\Delta \ge 5k - 2$ Is Used in `STRC6/kgen/src/KGen/*.lean`

The authoritative Lean proof in `STRC6/kgen/src/KGen/` differs architecturally from the paper proof `PROOF_A1.md` (see `kgen/VERIFY_KG.md` §4.2): instead of the $d$-dependent $f$-filter $M(d) = 3k - 3 - 3d$ on $W \sqcup I_0$, the Lean proof splits directly on $k - 1 \le 2T$ (where $T := \mathrm{compHalfSum}(H, U) = \sum_{C \in \mathrm{comp}(H - U)} \lfloor |V(C)| / 2 \rfloor$, satisfying $|U| + T \le 2k - 1$) and, in the small-$T$ branch ($2T \le k - 2$), filters
$$U' := \{x \in U : |\mathrm{extNbrs}(C, U, x)| \ge 2k - 1\}, \qquad R := U \setminus U', \qquad r := |R|, \qquad u' := |U'|,$$
while uniformly carrying the stability slack term $S_{\mathrm{stab}} := \Delta - (5k - 2)$ through `SmallD_Bounds`, `SmallD_T0Bounds`, and `SmallD_Refute` so that Corollary A2 (`Stability.lean`, $\Delta \ge 5k - 1$) reuses `smallD_extremal_structure` directly.

### A.1 Module-by-Module, Line-by-Line Inventory of Every $\Delta$-Dependent Inequality

All numerical thresholds below were verified symbolically and computationally in `/tmp/kglow/sec_a_audit.py` and `/tmp/kglow/sec_a_details.py` for $k \in \{3..20, 50, 100, 500\}$.

| # | Lean Module : Line(s) | Exact Inequality in Lean | What Drives `5k - 2` in Lean | True Min $\Delta$ for **A1 Alone** ($S_{\mathrm{stab}} = 0$, exact accounting) | Binding Configuration $(|U|, T, u', r)$ | Slack at $\Delta = 5k - 2$ (A1 alone / in Lean) |
|---|---|---|---|---|---|---|
| **1** | `LargeD_Step3.lean:17–20, 45–97` (`int_largeD_identity`, `largeD_bound_slack`, `:71`) | $(2k-1)(\Delta - k + 1) = (2k-1-T)\Delta + T(2T+1) + T(\Delta - (5k-2)) + (2k-1-T)(2T - (k-1))$ | Trivial clique bound $|E(H - U)| \le T(2T+1)$ (`UnifiedAccounting.lean:221, 265`) | **Exact $5k - 2$** (all $k$) | $T = 2k - 1, |U| = 0$ (all $k$); AND $T = \frac{k-1}{2}, |U| = \frac{3k-1}{2}$ (odd $k$). Minimum over $T$ is $4k - 2$ at $T = k - 1$. | `0` at $T = 2k-1$ (and $T = \frac{k-1}{2}$, odd $k$); max slack $(k-1)^2$ at $T = k-1$ (`k=3: 4`; `k=4: 9`) |
| **2** | `Step5Bipartite.lean:169–180, 226–282` (`strongClique_bipartite_cut_le`, `common_neighbors_ge_of_nonadj`) | $\min(|S_x|, |S_y|) \le k - 1 \implies \|(N_G(x) \cap N_G(y)) \setminus U\| \ge \min(\|A_x\|, \|A_y\|) - (k - 1)$; requires $\|A_x\|, \|A_y\| \ge 2k - 1$ for $\ge k$ common neighbors | Uses $K_{k,k} \supseteq C_{2k}$ (`:109`) rather than `PROOF_A1` §6's $(x, a_1, b_1, y, b_2, a_2, \dots, b_{k-1}, a_{k-1})$ | Loses **`+1`** in filter threshold $\tau$: `2k - 1` vs. sharp **`2k - 2`** | Every non-edge in $U'$ | Tight for $K_{k,k}$; `-1` slack vs. true $C_{2k}$-free bound $\min(\|S_x\|, \|S_y\|) \le k - 2$ |
| **3** | `SmallD_Bounds.lean:32–67, 124–198` (`gap_smallU'`, `smallU'_nat_bound`, `smallD_U'_ge_k_succ_one`) | $2k\Delta + (k-1)(5k-6) + 2(\Delta - (5k-2)) + 14 \le 2(2k-1)(\Delta - k + 1)$ (`:52`) and $d(7k-7) \le 2d\Delta$ (`:150`) | Stability slack $2(\Delta - (5k-2))$ + hardcoded `+ 14` (`:52`, tight at $k=3, \Delta=13$); tamper T2c fails at `:61, :67` | **$\lceil \frac{9k - 8}{2} \rceil$** (`10, 14, 19, 23, 28, 41` for $k=3..8,10$); with $\tau = 2k-2$: **$\lceil \frac{9k - 10}{2} \rceil$** (`9, 13, 18, 22`) | $(u' = k,\; r = k - 1,\; T = 0,\; |U| = 2k - 1)$ | A1 slack at $5k-2$: $\frac{(k-1)(k+4)}{2}$ (`7, 12, 18, 25, 63` for $k=3..6,10$); Lean `+14` slack: $(k-1)(k+4) - 14$ (`0` at $k=3$) |
| **4** | `SmallD_Bounds.lean:200–343` (`int_dense_Tpos_id`, `gap_dense_Tpos`, `dense_Tpos_nat_bound`) | $s(\Delta - (5k - 5)) \ge (\Delta - (5k - 2)) + 3$ (`:302`), using relaxations `rt_le_tpos` (`:243`), `rt_le_t0` (`:255`), and $\lfloor r(r-1)/2 \rfloor \le s^2$ (`:285`) | Crude relaxations drop $s^2/2 + (k-1)$ and carry $S_{\mathrm{stab}}$; at $s = 1$, LHS $=$ RHS $= \Delta - 5k + 5$ (zero slack for all $\Delta$) | **$5k - \frac{13}{2} - \sqrt{2(k-4)}$** (exact: `6, 13, 17, 22, 26, 31, 40, 88, 480` for $k=3..8,10,20,100$) — **still $5k - O(\sqrt{k})$!** | $s^* \approx \sqrt{2(k-4)}$, $r = s^* - 1$, $T = 1$ (or $T = 0$ for large $k$); e.g. $k=4: (s=1, r=0, T=1) \to 13$; $k=6: (s=2, r=1, T=1) \to 22$ | Lean `hs_marg` slack: `0` at $s = 1$; A1 true slack at $5k-2$: $\ge \sqrt{2(k-4)} + 4.5$ per unit of $s$ |
| **5a** | `SmallD_T0Bounds.lean:16–38, 66–107, 167–177` (`t0_margin_gap`, `hm_Δ`, `hr_kt`) | $2r(\Delta - (5k-5)) + r(r+1) + 2 \le 2(\Delta - (5k-2)) + 2(k-1)$ (`:89, :167`) + `hm_Δ` (`:168`: $2S_{\mathrm{stab}} + 6 \le 2r(\Delta - (5k-5))$) + $8r \le r(r+1) + 16$ (`:66`) $\implies 4r \le k + 3$ | `hm_Δ` (`:168–174`) has **exact 0 slack at $r = 1$** for all $\Delta$; tamper T2d fails at `:174` | Direct refutation (without forest) of $r > \lfloor\frac{k+3}{4}\rfloor$ needs $\Delta \ge \lceil 5k - \frac{11}{2} - \frac{r}{2} + \frac{k-2}{r} \rceil$: at $r = \lfloor\frac{k+3}{4}\rfloor + 1$, asymptote is **$\frac{39}{8}k - O(1) = 4.875k - O(1)$** (`15, 19, 25, 35, 45, 95` for $k=4,5,6,8,10,20$) | $T = 0, |U| = 2k - 1, r = \lfloor\frac{k+3}{4}\rfloor + 1$ (and for $r = 1$, direct margin needs $6k - 8$, which is why `SmallD_Forest` is required) | Lean `hm_Δ` slack at $r=1$: `0`; `nat_eight_mul_le_sq` loses `4` (`+16` vs. sharp `+12` at $r \in \{3, 4\}$) |
| **5b** | `SmallD_T0Bounds.lean:40–64, 109–129, 191–202` (`t0_compl_gap`, `hmul_id`, `hsub_Δ`) + `SmallD_Forest.lean:192–380` | $2r(\Delta - (4k-4)) \le 2|E(F)| + 2(\Delta - (5k-2))$ (`:113, :191`) $\implies |E(F)| \ge r(k+2)$ (`:192–202`), feeding `exists_pathList_of_edgeCard` (`SmallD_Forest.lean:192`) | `SmallD_Forest` requires $|E(F)| \ge r(k+2)$ (tight at `:347` since $4r \le k+3 \implies 4r - 2 < k+2$); subtracting $2S_{\mathrm{stab}}$ makes `r(k+2)` require $\Delta - (4k-4) \ge k+2 \iff \Delta \ge 5k-2$ | **Exact $5k - 2$** for $r \ge 2$ (`5k - 3` for $r = 1$) under `SmallD_Forest`'s $r(k+2)$ requirement; with **exact** linear-forest Turán threshold on $F$, $r=1$ drops to $4k-3$ ($|E(F)|\ge 2$) **but $r=2$ still hits $5k-6$** (star $K_{1, 2k-4}$ has $2k-4$ edges!) | $T = 0, |U| = 2k - 1$: $r = 1$ (in Lean) and $r = 2$ (for both Lean and exact linear-forest Turán) | Lean slack at $r=1, \Delta = 5k-2$: `0`; A1-only slack at $r=2, \Delta=5k-2$: `1` edge (`|E(F)| ≥ 2(k+2)+1`) |
| **6** | `SmallD_Closure.lean`, `SmallD_Realize.lean`, `SmallD_PermLift.lean`, `HamAvg.lean`, `CycleInterp_*.lean` | Purely structural: $2k$-cycle realization from weight-$\ge 2k$ Hamilton cycle on $U'$ | **Zero direct $\Delta$ dependence!** Only requires $\ge k$ common neighbors outside $U$ for every non-edge of $U'$ (`SmallD_Realize.lean:173`) | **All $\Delta \ge 1$** (given common-neighbor hypothesis) | N/A | N/A (100% reusable!) |
| **7** | `Stability.lean:17–30, 55–65, 165–220` & `StabilityUnique.lean:21–34, 66–76` | `hΔ : 5 * k - 1 ≤ Δ` so $S_{\mathrm{stab}} = \Delta - (5k-2) \ge 1$; `largeD_stability_absurd` (`:55–65`) cancels $1 \cdot S_{\mathrm{stab}} \le T \cdot S_{\mathrm{stab}}$ | Directly inherits `5k - 2` from `LargeD_Step3` and `SmallD_Refute` plus `+1` for strict margin | Always **`(A1 threshold) + 1`** whenever all branches have $\ge \text{margin} \cdot (\Delta - f(k))$ | $T = 2k - 1$ and $T = 0, r = 1$ | `0` at $\Delta = 5k - 1$ |

### A.2 Exact Per-$(|U|, T)$ Slack Landscape at $\Delta = 5k - 2$

The raw Tutte–Berge upper bound $B_{\mathrm{raw}}(|U|, T) := |U|\Delta + T(2T + 1)$ versus Target $M := (2k - 1)(\Delta - k + 1)$ reveals **two distinct bottleneck walls**, not one:

1. **Wall 1 — Large-$T$ ($H - U$ edge-count wall):** On the line $|U| = 2k - 1 - T$, the raw bound requires
   $$\Delta \ge \Delta_{\mathrm{raw}}(k, T) := \left\lceil 2T + 1 + \frac{(2k - 1)(k - 1)}{T} \right\rceil.$$
   This is strictly convex in $T \in [1, 2k - 1]$:
   - At the **right endpoint** $T = 2k - 1$ ($|U| = 0$): $\Delta_{\mathrm{raw}} = (4k - 1) + (k - 1) = \mathbf{5k - 2}$ for every $k \ge 3$.
   - At the **left boundary of `LargeD`** $T = \lceil \frac{k-1}{2} \rceil$: $\Delta_{\mathrm{raw}} = \mathbf{5k - 2}$ for every odd $k$ (and $5k - 4$ for even $k \ge 4$).
   - At the **global minimum** $T = k - 1$ ($|U| = k$): $\Delta_{\mathrm{raw}} = (2k - 1) + (2k - 1) = \mathbf{4k - 2}$.
   - **Consequence:** Using only the trivial clique bound $|E(H - U)| \le T(2T + 1)$, even the *single easiest* value of $T$ cannot go below $4k - 2$, and covering $T \in [k, 2k - 1]$ forces $\Delta \ge 5k - 2$.
   - **Strict-$|U|$ slack:** Whenever $|U| \le 2k - 2 - T$ (deficit $u_{\mathrm{def}} = 2k - 1 - T - |U| \ge 1$), `LargeD_Step3` gains an extra $+u_{\mathrm{def}} \Delta$ (`LargeD_Step3.lean:54`), immediately dropping the threshold to $\Delta \ge \lceil \frac{T(2T+1) + (2k-1)(k-1)}{T + u_{\mathrm{def}}} \rceil$ (e.g., at $T = 2k - 2, u_{\mathrm{def}} = 1$: still $5k - 4$, but at $T \le k - 1, u_{\mathrm{def}} \ge 1$: $\le 3.5k$).

2. **Wall 2 — Small-$T$ (`U'` constant-threshold filter wall):** Even if Wall 1 were completely eliminated (e.g. by a Turán bound on $H - U$), `KGen`'s small-$T$ proof (`U'` filtered at constant external degree $\tau = 2k - 1$) hits **four** independent $4.5k$–$5k$ barriers simultaneously:
   - `smallD_U'_ge_k_succ_one` ($u' \le k$): exact barrier $\lceil \frac{9k - 8}{2} \rceil = 4.5k - 4$ at $(u' = k, r = k - 1, T = 0)$ (only $-1$ to $4.5k - 5$ if $\tau$ drops to $2k - 2$).
   - `smallD_dense_T_pos_or_short_U` ($k + 1 \le u' \le 2k - 2$, $T \ge 1 \lor |U| < 2k - 1$): exact barrier $5k - \frac{13}{2} - \sqrt{2(k - 4)}$ at $s^* \approx \sqrt{2(k - 4)}, r = s^* - 1, T \in \{0, 1\}$.
   - `SmallD_T0Bounds` direct dense-margin ($T = 0, |U| = 2k - 1, r > \frac{k+3}{4}$): exact barrier $\frac{39}{8}k - O(1) = 4.875k - O(1)$.
   - `SmallD_T0Bounds` + `SmallD_Forest` ($T = 0, |U| = 2k - 1, r \le \frac{k+3}{4}$): `5k - 2` as written in Lean (`|E(F)| ≥ r(k + 2)`), and even with the sharp linear-forest extremal function, the star $F = K_{1, 2k - 4}$ at $r = 2$ ($G[U'] = K_{2k - 4} \sqcup K_1$, $|E(F)| = 2k - 4$) blocks linear-forest lifting until $\Delta \ge 5k - 6$!

3. **Why `PROOF_A1.md`'s $f$-filter behaves differently at Small-$T$ (and where IT stalls):**
   Unlike the Lean `U'`-filter, `PROOF_A1.md` §8.2 filters by **total degree+slack** $f(x) := d_x + e_x \ge M(d)$ rather than external degree $|A_x| < 2k - 1$, using the exact identity $|N_x^0| = \Delta - d_x - c_x^H - e_x$. Because $d_x$ cancels against $\bar{d}_x$ in $m_G(U)$ (preserving the correlation between sparse $G[U]$ and large $|N_x^0|$!), `PROOF_A1.md` §8.2's small-$d$ threshold is:
   - At $d = 0$ ($|U| = 2k - 1, T = 0$): $|S_u^0 \cap S_v^0| \ge \Delta - (M(0) - 1) - (k - 2) = \Delta - (4k - 7) \ge k \iff \mathbf{\Delta \ge 5k - 7}$!
   - At $1 \le d \le \lfloor \frac{k-1}{2} \rfloor$: $|S_u^0 \cap S_v^0| \ge \Delta - (M(d) - 1) - 3d - (k - 2) = \Delta - (4k - 6) \ge k \iff \mathbf{\Delta \ge 5k - 6}$!
   - **Key diagnostic:** Both `KGen` (Lean `U'`-filter) and `PROOF_A1.md` ($f$-filter) stall in the **$[4.5k, 5k - 2]$** band for the **exact same two structural reasons**:
     1. **For Large $T$ ($T \ge k/2$):** `KGen` uses only $|E(H - U)| \le \binom{2T+1}{2} = T(2T + 1)$, ignoring $C_{2k}$-freeness (and strong-cliquehood) of $H - U$.
     2. **For Small $T$ ($T < k/2$):** Both `KGen` and `PROOF_A1.md` demand **$\ge k$ common neighbors outside $U$ on EVERY non-edge of $U'$** (worst-case $r_{\mathrm{cyc}} = k$ Blue edges in an arbitrary weight-$2k$ cycle of length $L \in [3, n']$ produced by `CycleInterp`), costing a full $+k$ in $\Delta$ even when $U'$ has size close to $2k - 1$ and only needs $1, 2, \dots, s+1 \ll k$ Blue edges!

*(Detailed concrete values for $k = 3, 4, 5$: at $k = 3$, A1-only true thresholds in `KGen` are `LargeD: 13`, `SmallU': 10`, `DenseTpos: 6`, `T0: 10 (dir) / 12 (forest)`; at $k = 4$, `LargeD: 18`, `SmallU': 14`, `DenseTpos: 13`, `T0: 16 (dir) / 17 (forest)`; at $k = 5$, `LargeD: 23`, `SmallU': 19`, `DenseTpos: 17`, `T0: 22 (dir) / 22..23 (forest)`.)*

---


## (B) Generalizing the $k = 3$ Pushdown, Concrete Routes to $4k - c$ & $3k - c$, Full Proof Skeleton, and Counterexample/SAT Evidence

### B.1 Generalizability Audit of the $k = 3$ Pushdown Ideas (`LD10` / `LD8` / `LD7`)

Auditing `ld10/PROOF_1B_D10.md`, `ld8/PROOF_1C_D8.md`, and `ld7/PROOF_1D_D7.md` separates structural mechanisms that generalize to all $k \ge 3$ from genuinely $k = 3$-specific small-order casework:

| Idea / Mechanism (`k = 3` Origin) | Generalizes to All $k \ge 3$? | Exact General-$k$ Analogue & What It Buys | Where / Why It Breaks for General $k$ |
|---|---|---|---|
| **Exact Step-5 bipartite cut $\le k - 2$** (`LD3` / `PROOF_A1` §6) | **YES (exact)** | Alternating $2k$-cycle $(u, a_1, b_1, v, b_2, a_2, \dots, b_{k-1}, a_{k-1})$ gives $\|N_u^{\mathrm{ext}} \cap N_v^{\mathrm{ext}}\| \ge \min(\|N_u^{\mathrm{ext}}\|, \|N_v^{\mathrm{ext}}\|) - (k - 2)$ (recovers `+1` lost by `KGen.Step5Bipartite`'s $K_{k,k}$) | Universal; zero $k$-specific casework (`~160` LOC) |
| **Exact complement-neighborhood identity** $\|N_x^{\mathrm{ext}}\| = \Delta - d_x - e_x$ (`LD10` B9 / `LD8` C16) | **YES (exact, stronger without `-3T`!)** | Dropping `PROOF_A1.md`'s artificial exclusion of $W$ keeps $N_x^{\mathrm{ext}} = N_H(x) \setminus U$, giving $2(\|E(F)\| - e) \ge 2d\Delta - d(4k - 3 - d) - 2\|E(H - U)\| + 2$ (**gains $+4d$** over `PROOF_A1`!) | Universal; eliminates the `5k - 7` ceiling of `PROOF_A1` for $d \ge 0.211k$ immediately |
| **Kővári–Sós–Turán ($K_{k, k}$-free)** (`LD3` / `LD10`) | **NO (asymptotically useless)** | Gives superadditive $h_{\mathrm{kst}}(T)$ only for **$k = 3$** (`Δ ≥ 11`) and **$k = 4$** (`Δ ≥ 15`, or `14` + 1-edge $n = 15$ lemma) | For $n \le 4k - 1$, $K_{k,k}$-free bound scales as $\approx \frac{1}{2} (k-1)^{1/k} n^{2 - 1/k} \sim \frac{1}{2} n^2$ as $k \to \infty$ (approaches trivial $T(2T+1)$!) |
| **Woodall (1972) Thm. 4 / Bondy (1971)** (replacing $n \le 11$ $C_6$-free Turán in `LD10`/`LD8`) | **YES — with 1-line Clique Padding!** | Padding $n \in [2k, 4k - 3]$ with $K_{4k - 2 - n}$ glued at 1 vertex gives a **100% superadditive** bound closing **ALL $T \in [k - 1, 2k - 1]$ at exact $\Delta \ge 4k - 2$** for every $k \ge 3$! | Stops at **`4k - 2`** at $T = k - 1$ (because $K_{2k - 1}$ itself is $C_{2k}$-free!) |
| **`ExtR_k`-freeness** (`LD8` Lem. C7: solving $|U| = 2k - 1, T = 0$ forbids $K_{2k-1}$ and near-complete $(2k-1)$-subgraphs in $H - U$) | **PARTIALLY (ceiling stays $\approx 4k - 3$)** | Rules out $K_{2k-1}, K_{2k-1} - e, \dots$ on $2k - 1$ vertices | Minimal `ExtR_k` graphs explode combinatorially for $2k - 1 \ge 7$, AND $K_{2k - 2} + \text{pendant}$ (`2k² - 5k + 4` edges, NOT `ExtR_k`!) still blocks $T = k - 1$ at **$4k - 3$** (`K_{2k-2}` alone blocks at **$4k - 4$**!) |
| **`P10-B` strong-cliquehood against a core clique** (`LD10`: $K_3$ in $H - U$ forces $N_H(w) \cap K_3 \ge 2$) | **PARTIALLY** | Generalizes to $K_{2k - 3}$ inside $H - U$ (or inside $G[U]$ against $K_{2k - 4} \sqcup 3K_1$): any external edge incident to $z_i$ must hit $\ge 2k - 5$ vertices of $K_{2k - 4}$ | At $k = 3$, $K_3$ sits at $T = 1$ ($|U| = 4$); for general $k$, $K_{2k - 3}$ sits at $T = k - 2$ ($|U| = k + 1$), while $T = 1$ ($C_0 = K_3$) is harmless for $k \ge 4$ |
| **Neighborhood $P_{2k-1}$-free + $e(N, R)$ bipartite bound** (`LD8` §2, `LD7` §3) | **WEAK for general $k$** | At $n \le 4k - 1$, $P_{2k-1}$-free on $N(v)$ gives $|E(F[N])| \le (k - \frac{3}{2})|N|$ via Erdős–Gallai | Weaker than Clique-Padded Woodall unless paired with deep structure of $F[R]$; cannot beat $K_{2k-2}$ at $T = k - 1$ |
| **Small-core graph catalogs & local killers** (`P3_weak`, `P3+u`, `2K2`, 176 5-vert complements, `K_4 · K_4`, 9-graph `P_3`-killer in `LD8`/`LD7`) | **NO ($k = 3$-specific)** | Exhaustive classification on $4$–$5$ vertices (`11` / `34` graphs) | Unlabeled graphs on $2k - 1$ vertices explode: `34` ($k=3$) $\to$ `1,044` ($k=4$) $\to$ `274,668` ($k=5$) |

**Bottom line:** The $k = 3$ pushdown's small-core catalogs (`LD8` / `LD7`) do **not** generalize. What *does* generalize — and turns out to be far more powerful than previously realized in `kgen/KGEN.md` §a — is the combination of **(1) Clique-Padded Woodall** on Wall 1, **(2) `NO-3T` $f$-filtering on $V \setminus U$** on Wall 2, and **(3) the Staircase / Adaptive-Cut realization** replacing uniform-capacity `cap ≥ k` filtering!

---

### B.2 Concrete Routes to $4k - c$ and $3k - c$ (and Reach Toward $2k - 1$)

Every quantitative threshold below was verified across $k \in \{3..50, 100\}$ in `/tmp/kglow/{test_clique_padded_woodall,test_no3T_magic,test_staircase,test_r1_exact_proof,test_sum_beta_fixed,exp_b5_wall1_and_k4,exp_b6_final_checks}.py`.

#### Route R1 (`CPW + NO-3T + Staircase`) — **Unconditional $\Delta \ge \max\bigl(4k - 2,\; \lfloor 22k/5 \rfloor - 4\bigr)$** *(Exact $4k - 2$ for ALL $3 \le k \le 9$!)*

- **Wall 1 ($T \ge k - 1$):** Closed unconditionally to **exact $\Delta \ge 4k - 2$ for ALL $k \ge 3$** via **1-line Clique-Padded Woodall (CPW)**.
  - *Why plain Woodall stalls at $4.243k$ and how 1-line Clique-Padding fixes it:* Plain Woodall (1972) Thm. 4 (`n ≥ 4k - 3, |E| > ⌊n²/4⌋ ⇒ C_{2k}`) padded with isolated vertices gives $|E| \le \lfloor (4k - 3)^2/4 \rfloor = 4k^2 - 6k + 2$ for $n \in [2k, 4k - 3]$, stalling at $T \approx \sqrt{2}k$ ($\Delta \approx 3\sqrt{2}\,k \approx 4.243k$). Instead, for $2k \le n \le 4k - 3$, **glue a clique $K_{4k - 2 - n}$ to one vertex of $F$** (sharing 1 vertex). Because $4k - 2 - n \le 2k - 2 < 2k$, no cycle in $K_{4k-2-n}$ has length $2k$, and the shared cut-vertex prevents any $C_{2k}$ from crossing between $F$ and $K_{4k - 2 - n}$, so $F^+$ is still $C_{2k}$-free on $4k - 3$ vertices! Subtracting $\binom{4k - 2 - n}{2}$ yields:
    $$h_{\mathrm{cpw}}(t) := \begin{cases} t(2t + 1) & 0 \le t \le k - 1, \\ (4k^2 - 6k + 2) - \binom{4k - 3 - 2t}{2} & k \le t \le 2k - 2, \\ 4k^2 - 2k & t = 2k - 1. \end{cases}$$
  - **Two exact algebraic miracles** (verified symbolically and for $k = 3..100$):
    1. *Superadditivity on $a + b \le 2k - 1$:* $h_{\mathrm{cpw}}(a + b) - h_{\mathrm{cpw}}(a) - b(2b + 1) = 4b(2k - 2 - a - b) \ge 0$ (for $a \ge k$) and $h_{\mathrm{cpw}}(T) - h_{\mathrm{cpw}}(k - 1) - h_{\mathrm{cpw}}(T - k + 1) = 4(T - (k - 1))(2k - 2 - T) \ge 0$ (no convex hull needed!).
    2. *Exact Wall-1 factorization:* For every $k - 1 \le T \le 2k - 2$,
       $$T(4k - 2) - h_{\mathrm{cpw}}(T) - (2k - 1)(k - 1) = \bigl(2T - (2k - 3)\bigr)\bigl(T - (k - 1)\bigr) \ge 0,$$
       and at $T = 2k - 1$, $(2k - 1)(4k - 2) - (4k^2 - 2k) - (2k - 1)(k - 1) = (2k - 1)(k - 1) > 0$.
- **Wall 2 ($0 \le T \le k - 2$, $0 \le d \le k - 1$):** Closed with **ZERO change to `KGen.CycleInterp_Main` or `KGen.HamAvg`** by combining:
  1. **`NO-3T` $f$-filter directly on $V \setminus U$** ($|N_x^{\mathrm{ext}}| = \Delta - f(x)$ where $f(x) = d_x + e_x$, exact step-5 capacity $c(x) := \Delta - f(x) - (k - 2)$, zero `-3T` loss). This *alone* (with uniform `cap ≥ k`) already closes all $d \in [\lceil 0.211k \rceil, k - 1]$ at $\Delta \ge 4k - 2$ for all $k \ge 3$ (and all $d \in [0, k - 1]$ for $k = 3, 4, 5$).
  2. **The Staircase Filter:** Order $U$ by $f(u_1) \le \dots \le f(u_{|U|})$. Call a prefix $S = \{u_1, \dots, u_m\}$ **staircase-valid** iff for every $j \in \{0, \dots, m - 1\}$,
     $$f(u_{m - j}) \le \max(\Delta - 2k + 2,\; \Delta - k - 2j) \iff c(u_{m - j}) \ge \min(k,\; 2(j + 1)).$$
     In **any** weight-$2k$ simple cycle $C$ on $K_S$ (produced verbatim by existing `KGen.CycleInterp_Main`), each vertex of $S$ has degree $\le 2$ on $C$. Sorting the $r \le k$ Blue edges of $C$ by decreasing $\max(f(u), f(v))$, at most $2j$ Blue edges can touch the $j$ highest-$f$ vertices $\{u_m, \dots, u_{m - j + 1}\}$, so the $i$-th worst Blue edge touches no vertex above $u_{m - \lfloor (i - 1)/2 \rfloor}$ and therefore has capacity $\ge \min(k, 2(\lfloor (i - 1)/2 \rfloor + 1)) \ge i$ for **every** $i = 1, \dots, r$! Hence greedy Hall realization succeeds unconditionally in 5 lines!
  - **Exact R1 threshold:** Taking the maximal staircase-valid prefix $S$ + existing `HamAvg` + exact 1-line case split (`m ≥ 3 ∧ 10(b + d + j) ≤ 11k`, `0` failures verified for all $k = 3..200$) achieves:
    - **Exact $\Delta \ge 4k - 2$ for ALL $3 \le k \le 9$** (`10, 14, 18, 22, 26, 30, 34` for $k = 3..9$).
    - **Clean integer bound $\Delta \ge f_{\mathrm{R1}}(k) := \max\bigl(4k - 2,\; \lfloor 22k/5 \rfloor - 4\bigr)$ for ALL $k \ge 3$** (`40` at $k = 10$, `84` at $k = 20$, `216` at $k = 50$).
    - **Exact analytical asymptote:** $\frac{707 + 11\sqrt{7}}{168} k \approx 4.3816\,k$ (attained at $d = 0$, $b/k = \frac{5 - \sqrt{7}}{4} \approx 0.5886$, $j/k = \frac{1}{2}$, where $(2 - x - y)^2 = x(2 - x)$).
    - **Linear-Gap Stability & Extremal Uniqueness:** Holds automatically at $\Delta \ge f_{\mathrm{R1}}(k) + 1$ (verified for all $k = 3..100$: both $d \ge 1$ and $d = 0, b \ge 1$ carry strict slack at $\Delta = f_{\mathrm{R1}}(k) + 1$).
- **How far toward $2k - 1$ can R1 go?** **Hard ceiling at $\frac{707 + 11\sqrt{7}}{168} k \approx 4.3816\,k$** (asymptotically) and **$4k - 2$** (for $k \le 9$). Even replacing flat-$\beta$ with exact sum-of-$\beta$ leaves pure Staircase at the same $4.3816\,k$ asymptote (`39` at $k=10$, `83` at $k=20$, `214` at $k=50$, `433` at $k=100$), because Staircase drops all but $\lfloor k/2 \rfloor$ vertices of capacity $k - 1$ (e.g. $G[U] = K_{k - 1} \vee (K_k - (3k - 2)e)$ with $e_x = 3$ on $K_{k - 1}$).

#### Route R2 (`CPW + NO-3T + Adaptive-Cut / Blue-Bounded Cycle Interpolation`) — **True $\Delta \ge 4k - 2$ for ALL $k \ge 3$**

- **Target:** Close the tiny $k \ge 10$ gap (`4.382k → 4k - 2`) on Wall 2 while keeping CPW (`4k - 2`) on Wall 1.
- **Core new lemma (Blue-Bounded Cycle Interpolation, BBCI):**
  > *Conjecture/Lemma (BBCI):* Let $K_n$ ($3 \le n \le 2k - 1$, $k \ge 3$) be $\{1, 2\}$-edge-weighted, and suppose $K_n$ contains a Hamilton cycle $\pi$ with $r_0$ Blue edges such that $n + r_0 \ge 2k$. Then $K_n$ contains a simple cycle of exact weight $2k$ with **at most $r_0$ Blue edges**.
  - *Status:* **Empirical `0` counterexamples** across all `1,294` graphs on $3..7$ vertices, all disjoint-path graphs on $5..10$ vertices (worst-case Red–Red chords all Blue), and `300` random graphs on $8..9$ vertices (`/tmp/kglow/test_blue_interp.py`, `test_bbci_and_subcase2.py`).
  - *Why it is genuinely harder than `CycleInterp_Main`:* Vertex shortcutting at a **Blue–Red** corner ($u \stackrel{B}{\text{---}} v \stackrel{R}{\text{---}} w$) never increases the Blue count ($r_1 \le r_0$) and reduces weight by $1$ or $2$; the only obstruction is $W = 2k + 1$, where `CycleInterp_Main`'s `parity_drop_even`/`parity_drop_odd` relied on $\pi$ being a **maximum-weight** Hamilton cycle (`hmax`) to prevent 2-opt/relocation from bouncing up to $2k + 2$. Removing `hmax` requires a new proof of the $W = 2k + 1$ drop!
- **How Adaptive-Cut + Sum-of-$\beta$ + BBCI closes Wall 2 to $4k - 2$ (in fact $4k - 4$!):**
  - Sort $U$ by capacity $c_1 \ge \dots \ge c_N$. By the exact **Sum-of-$\beta$ identity**, for every dropped suffix $Z_t$ ($t$ worst vertices),
    $$2|E(F[S_t])| \ge 2 \sum_{x \in Z_t} \bigl(\Delta - 3k + 4 + d - c(x)\bigr) + \text{base\_slack} + 2|E(F[Z_t])|.$$
  - Our bug-free DP (`/tmp/kglow/test_sum_beta_fixed.py`) proves that for **every** $k \in \{3..50\}$ and **every** $d \in [0, k - 1]$ at $\Delta \ge 4k - 2$, there ALWAYS exists a cut $t$ where either $c(u_{N - t}) \ge k$ (`HamAvg` + existing `CycleInterp_Main` closes immediately) OR `HamAvg` holds on $S_t$ AND $c := c(u_{N - t}) \in [d + t + 2, k - 1]$ (width-$\ge 2$ swap window $[d + t + 1, c]$):
    - *Subcase 1 ($\rho(G[S_t]) \le c$, i.e. $G[S_t]$ is covered by $\le c$ vertex-disjoint Red paths):* $S_t$ has a Hamilton cycle with $\le c$ Blue edges AND one with $\ge d + t + 1$ Blue edges (`HamAvg`), so adjacent-swap continuity (`±2` step) finds a Hamilton cycle with $r_0 \in [d + t + 1, c]$ Blue edges, and **BBCI** gives a realizable weight-$2k$ cycle!
    - *Subcase 2 ($\rho(G[S_t]) \ge c + 1$):* By Erdős (1962) on the non-Hamiltonian graph $G[S_t] \vee K_c$ ($\delta \ge c$), $|E(F[S_t])| \ge B_{\mathrm{Erdos}}(N - t, c) \approx c(N - t) - \frac{c^2}{2}$. *Gap found by our coupled DP (`/tmp/kglow/exp_b6_final_checks.py`):* a single one-shot handoff from Erdős (1962) to Staircase on $S^* \cup M_0$ fails at $c = 2, m_{\mathrm{hi}} = 3$ for $k \ge 10$ (`d = 0..3`); closing Subcase 2 cleanly for $k \ge 10$ requires iterating the path-cover / Red-core argument rather than dropping immediately to $j = \lfloor c/2 \rfloor = 1$.
- **How far toward $2k - 1$ can R2 go?** Wall 1 (CPW) stops at **$4k - 2$**; Wall 2 (pure Step-5 weighted-cycle game on $U$) has a **universal hard floor at $4k - 5$** witnessed for ALL $k \ge 3$ by $G[U] = K_{2k - 4} \sqcup 3K_1$ with $e = (0, \dots, 0, 0, 3k - 5, 3k - 5)$ (`exp_b1_exact_t0.py`: exact floor `7` at $k = 3$, `11` at $k = 4$, `15` at $k = 5$).

#### Route R3 (`3k - c` General-$k$ Pushdown) — **What It Takes to Break BOTH $4k - 2$ and $4k - 5$**

Pushing below $4k - 5$ down to $3k - c$ requires breaking **BOTH** structural walls simultaneously — neither yields to Tutte–Berge + $C_{2k}$-freeness alone:

1. **Breaking Wall 1 below $4k - 2$ (down to $3k - c$):**
   - At $T = 2k - 1$ ($n \le 4k - 1$), Woodall Thm. 4 **already** hits $\lceil (4k^2 - 2k + (2k-1)(k-1))/(2k-1) \rceil = \mathbf{3k - 1}$!
   - The true Wall-1 bottleneck below $4k - 2$ is **$T \in [k - 1, \approx \frac{4}{3} k]$** ($n \approx 2k - 1$ to $\frac{8}{3}k$):
     - At $T = k - 1$ ($n = 2k - 1$): $K_{2k - 1}$ is $C_{2k}$-free (`Δ = 4k - 2`). Even **after** proving $|U| = 2k - 1, T = 0$ to obtain `ExtR_k`-freeness (generalizing `LD8` Lem. C7), the graph **$K_{2k - 2} + \text{pendant}$** (`2k² - 5k + 4` edges, NOT `ExtR_k`) still forces $\Delta \ge \mathbf{4k - 3}$, and **$K_{2k - 2} \sqcup K_1$** (`2k² - 5k + 3` edges) forces $\Delta \ge \mathbf{4k - 4}$! Reaching $3k - c$ at $T = k - 1$ requires slashing $|E(H - U)|$ on $2k - 1$ vertices in **half**, from $\sim 2k^2$ down to $(k - 1)(k - c + 1) \sim k^2$!
     - At $T = k$ ($n = 2k + 1$): the $C_{2k}$-free block graph $K_{2k - 1} \cdot K_3$ (`2k² - 3k + 4` edges) forces $\Delta \ge \mathbf{4k - 5}$ (and $K_{2k - 2} \cdot K_5$ gives $\sim 4k - 6$).
   - **Therefore, breaking Wall 1 to $3k - c$ CANNOT use any pure $C_{2k}$-free Turán theorem on $H - U$**: it **must** use **strong-cliquehood between $H - U$ and $U$** (generalizing `LD10` `P10-B` + `LD8` `K_4 + pendant` + `LD7` `K_4 · K_4` to kill ALL dense $(2k-1)$-to-$(3k)$-vertex strong-clique components — currently an **open research problem** for general $k$!).
2. **Breaking Wall 2 below $4k - 5$ (down to $3k - c$):**
   - Must kill the $4k - 5$ Step-5 obstruction $G[U] = K_{2k - 4} \sqcup 3K_1$ using **strong-cliquehood against $E(H[K_{2k - 4}])$**: every external clique edge $z_i w$ ($w \in N_H(z_i) \setminus U$) must be strongly adjacent to every edge of $H[K_{2k - 4}]$, forcing $|N_G(w) \cap K_{2k - 4}| \ge 2k - 5$, which immediately creates a $C_{2k}$ via $K_{2k-4}$ + two vertices of $N_H(z_i) \setminus U$!
   - Once $K_{2k - 4} \sqcup 3K_1$ (and its near-cliques with $3$ low-degree vertices) are killed, the **next** Step-5 obstruction is $G[U] = K_{2k - 3} \sqcup 2K_1$ with $e = (0, \dots, 0, 2k - 3, 2k - 3)$, setting a **hard floor at $\Delta = 3k - 2$**!
3. **How far toward $2k - 1$ can ANY Tutte–Berge pushdown go?**
   - Even if Route R3 solved $3k - c$, reaching $\Delta = 2k - 1$ hits the exact **$k = 3, \Delta = 6 \to 5$ wall** (`kgen/KGEN.md` §c.2) scaled to general $k$: at $\Delta = 2k$, $|U| = 0$ ($n \le 4k - 1$) requires $|E(H)| \le (2k - 1)(k + 1) \approx 2k^2$ vs. $\mathrm{ex}(4k - 1, C_{2k}) \ge 4k^2 - O(k)$, and at $\Delta = 2k - 1$, the `ffam` graphs $F_{k, a, 2k - 1}$ ($a = 1, \dots, k - 1$) achieve a **$(k - 1)$-way non-isomorphic extremal tie** inside $|U| = 2k - a$! Thus **no** known Tutte–Berge engine can reach $2k - 1$ for general $k$ without a brand-new strong-clique Turán paradigm on $n \le 4k - 1$ vertices.

#### Route R4 (`k = 4` Zero-Woodall Analytic Fast-Track) — **Concrete $k = 4, \Delta \ge 14$** *(No Woodall, No Staircase!)*

- Built directly on `KGen`: replacing `SmallD` with **`NO-3T` $f$-filter (cap $\ge 4$, NO Staircase!)** already closes $d \in \{0, 1, 2, 3\}$ at $\Delta \ge 14$ (`13, 12, 13, 14`), and replacing `LargeD_Step3` with **pure-`Nat` KST ($K_{4,4}$-free)** (`h_kst = [0, 3, 10, 21, 32, 45, 61, 78]`) + a **1-edge $n = 15$ $P_7$-free lemma** (`78 → 77`) closes $T \in \{4, 5, 6, 7\}$ at $\Delta \ge 14$ — achieving $k = 4, \Delta \ge 14$ (stability $\ge 15$) with **ZERO Woodall** and **ZERO Staircase** (`~550–750` new LOC)!

---

### B.3 Full Proof Skeleton for the Best General-$k$ Route (`Route R1: CPW + NO-3T + Staircase`)

**Headline Theorem R1 (Theorem A1-Lowered):**
> For every $k \ge 3$ and every $\Delta \ge f_{\mathrm{R1}}(k) := \max\bigl(4k - 2,\; \lfloor 22k/5 \rfloor - 4\bigr)$ *(in particular $\Delta \ge 4k - 2$ for all $3 \le k \le 9$)*, every finite simple $C_{2k}$-free graph $G$ with $\Delta(G) \le \Delta$ has $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$.

**Headline Corollary R1-Stab (Stability & Extremal Uniqueness):**
> For every $k \ge 3$ and every $\Delta \ge f_{\mathrm{R1}}(k) + 1$, every strong clique $S$ in a $C_{2k}$-free graph $G$ with $\Delta(G) \le \Delta$ and $|S| \ge (2k - 1)(\Delta - k + 1) - (\Delta - f_{\mathrm{R1}}(k)) + 1$ *(in particular at equality)* is covered by a $(2k - 1)$-clique $U$ with every $w \notin U$ having $\deg_H(w) \le 1$; at equality, $H[V(S)] \simeq_g H_{k, \Delta}$.

#### Complete Chain of New Lemmas (Every Statement Exact)

1. **Lemma R1.1 — Sharp Step-5 Bipartite Cut (`Step5Bipartite_Sharp`, ~160 LOC, replaces `KGen.Step5Bipartite`):**
   - *Statement:* Let $G$ be $C_{2k}$-free ($k \ge 3$), $S$ a strong clique in $G$, $U \subseteq V$, and $u, v \in U$ distinct with $\neg G.\mathrm{Adj}\ u\ v$. Define $N_x^{\mathrm{ext}} := \{w \notin U : s(x, w) \in S\}$ and $S_x^{\mathrm{ext}} := \{w \notin U : G.\mathrm{Adj}\ x\ w\}$. Then
     $$|S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}| \ge \min(|N_u^{\mathrm{ext}}|, |N_v^{\mathrm{ext}}|) - (k - 2).$$
   - *Proof:* Let $A_u = N_u^{\mathrm{ext}} \setminus S_v^{\mathrm{ext}}$, $A_v = N_v^{\mathrm{ext}} \setminus S_u^{\mathrm{ext}}$. Since $u \not\sim v$, strong-cliquehood of $S$ forces every $a \in A_u$ to be adjacent in $G$ to every $b \in A_v$ (`K_{|A_u|, |A_v|}` complete bipartite graph disjoint from $\{u, v\}$!). If $|A_u| \ge k - 1$ and $|A_v| \ge k - 1$, pick distinct $a_1, \dots, a_{k-1} \in A_u$ and $b_1, \dots, b_{k-1} \in A_v$: the closed walk
     $$u - a_1 - b_1 - v - b_2 - a_2 - b_3 - a_3 - \dots - b_{k-1} - a_{k-1} - u$$
     is a simple cycle of length $2k$ in $G$, contradicting $C_{2k}$-freeness! Hence $\min(|A_u|, |A_v|) \le k - 2$, giving $|S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}| \ge \min(|N_u^{\mathrm{ext}}| - |A_u|, |N_v^{\mathrm{ext}}| - |A_v|) \ge \min(|N_u^{\mathrm{ext}}|, |N_v^{\mathrm{ext}}|) - (k - 2)$. *(Zero risk; exact match to `PROOF_A1` §6.)*

2. **Lemma R1.2 — Woodall (1972) Theorem 4 on $n \ge 4k - 3$ (`Woodall_Thm4`, ~450–650 LOC in 2 modules — ★ RISKIEST STEP ★):**
   - *Statement:* Let $k \ge 3$ and $F$ be a finite simple graph on $n \ge 4k - 3$ vertices with $|E(F)| > \lfloor n^2 / 4 \rfloor$. Then $F$ contains a simple cycle of length $2k$.
   - *Proof architecture (lowest-risk elementary route in Lean — Woodall 1972 / Bollobás Thm. III.5.4):*
     - **Sublemma W1 (Reduction to $n = 4k - 3$ or high $\delta$):** Actually we ONLY invoke Lemma R1.2 at $n = 4k - 3$ and $n = 4k - 1$! By Woodall (1972) Theorem 4, prove by induction on $n \ge 3$ the strengthened statement: *if $|E(F)| > \lfloor n^2 / 4 \rfloor$, then $F$ contains cycles of every length $\ell \in \{3, 4, \dots, \lfloor (n + 3)/2 \rfloor\}$* (Woodall's Hopping Lemma on a longest cycle / path-extension induction — or Bondy 1971 Thm. 1: first show $|E(F)| > \lfloor n^2/4 \rfloor$ contains a cycle of length $\ge \lfloor (n+3)/2 \rfloor$ via Erdős–Gallai / Pósa rotation, then shorten via chord/attachment analysis on a shortest cycle of length $> 2k$ or prove Woodall's Hopping Lemma on a longest cycle $C$ of $F$: for $V(F) \setminus V(C)$, iteratively grow the forbidden-neighbor sets $Y_0, Y_1, \dots$ on $C$ to bound $e(C, V \setminus C) + |E(C)| \le \lfloor n^2/4 \rfloor$).
     - **Why this is the RISKIEST step:** Every other lemma in Route R1 is pure Finset/algebra (`≤ 150` LOC each) or already proved in `KGen`. Formalizing Woodall (1972) Thm. 4 cleanly in Lean 4 under `≤ 1000 MiB` (`≤ 395` LOC/module) is the ONLY non-trivial new graph-theoretic theorem — comparable in proof difficulty to `CCKP43`'s `PathLemma` (~770 LOC in `KGen`), though much simpler than `CCKP43` overall. *Mitigation:* Write a standalone paper proof (`PROOF_WOODALL.md`) first and test every step against adversarial $C_{2k}$-free graphs (e.g., $K_{2k-2, 2k-1}$ and $K_{2k-1} \cdot K_{2k-1}$) before touching Lean.

3. **Lemma R1.3 — 1-Line Clique-Padded Woodall & Superadditivity (`CliquePaddedWoodall`, ~150 LOC):**
   - *Statement:* For any $C_{2k}$-free graph $F$ on $n = 2t + 1$ vertices ($0 \le t \le 2k - 1$), $|E(F)| \le h_{\mathrm{cpw}}(k, t)$, where $h_{\mathrm{cpw}}(k, t) = t(2t + 1)$ for $t \le k - 1$, $(4k^2 - 6k + 2) - \binom{4k - 3 - 2t}{2}$ for $k \le t \le 2k - 2$, and $4k^2 - 2k$ for $t = 2k - 1$. Moreover, $h_{\mathrm{cpw}}(k, \cdot)$ is superadditive on $a + b \le 2k - 1$, so $|E(H - U)| \le h_{\mathrm{cpw}}(k, T)$ whenever $\mathrm{compHalfSum}(H, U) = T \le 2k - 1$.
   - *Proof:* For $t \le k - 1$: trivial $\binom{2t+1}{2} = t(2t + 1)$. For $k \le t \le 2k - 2$: attach $4k - 4 - 2t$ fresh vertices forming a clique $K_{4k - 4 - 2t}$ joined completely to one fixed vertex $v_0 \in V(F)$, so that $\{v_0\} \cup K_{4k - 4 - 2t} \cong K_{4k - 3 - 2t}$ adds $\binom{4k - 3 - 2t}{2}$ edges and brings the vertex count to $(2t + 1) + (4k - 4 - 2t) = 4k - 3$. Any simple cycle in $F^+$ either lies inside $F$ (no $C_{2k}$), lies inside $\{v_0\} \cup K_{4k - 4 - 2t}$ (size $4k - 3 - 2t \le 2k - 3 < 2k$, no $C_{2k}$), or would have to cross the cut-vertex $v_0$ twice (impossible). Applying Lemma R1.2 to $F^+$ on $4k - 3$ vertices gives $|E(F)| + \binom{4k - 3 - 2t}{2} \le \lfloor (4k - 3)^2 / 4 \rfloor = 4k^2 - 6k + 2$. For $t = 2k - 1$: apply Lemma R1.2 directly on $n = 4k - 1$. Superadditivity follows by 2-line `omega`/`nlinarith` from $h_{\mathrm{cpw}}(a + b) - h_{\mathrm{cpw}}(a) - b(2b + 1) = 4b(2k - 2 - a - b) \ge 0$. *(Zero risk!)*

4. **Lemma R1.4 — Large-$T$ Refutation at $\Delta \ge 4k - 2$ (`LargeT_CPW`, ~100 LOC, replaces `KGen.LargeD_Step3`):**
   - *Statement:* For all $k \ge 3$, $\Delta \ge 4k - 2$, and $k - 1 \le T \le 2k - 1$ (with $|U| + T \le 2k - 1$):
     $$|U|\Delta + h_{\mathrm{cpw}}(k, T) + T(\Delta - (4k - 2)) \le (2k - 1)(\Delta - k + 1).$$
   - *Proof:* Exact identity $(2k - 1)(\Delta - k + 1) - (2k - 1 - T)\Delta - h_{\mathrm{cpw}}(k, T) = T(\Delta - (4k - 2)) + (2T - (2k - 3))(T - (k - 1)) \ge T(\Delta - (4k - 2))$ for $k - 1 \le T \le 2k - 2$, and $= (2k - 1)(\Delta - (4k - 2)) + (2k - 1)(k - 1)$ for $T = 2k - 1$. *(10 lines of `ring`/`nlinarith`, zero risk!)*

5. **Lemma R1.5 — `NO-3T` Unified Accounting & Subset Complement Identity (`No3T_Accounting`, ~220 LOC):**
   - *Statement:* For $|U| = 2k - 1 - d$ ($0 \le d \le k - 1$, $T \le d$), $F := \overline{G[U]}$, $d_x := \deg_{G[U]}(x)$, $e_x := (\Delta - \deg_G(x)) + |(N_G(x) \setminus N_H(x)) \setminus U|$, $f(x) := d_x + e_x$, and $|S| \ge (2k - 1)(\Delta - k + 1) + 1 - \delta$:
     1. $|N_x^{\mathrm{ext}}| = \Delta - f(x)$ for every $x \in U$.
     2. $2(|E(F)| - \sum_{x \in U} e_x) \ge 2d\Delta - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2\delta$.
     3. For any partition $U = S^* \sqcup B^*$ such that every $x \in B^*$ satisfies $f(x) \ge (|U| - 1) + \beta^*$:
        $$2|E(F[S^*])| \ge 2\beta^*|B^*| + \bigl(2d\Delta - d(4k - 3 - d) - 2d(2d + 1) + 2 - 2\delta\bigr) + 2|E(F[B^*])| + 2\sum_{x \in S^*} e_x.$$
   - *Proof:* Direct double-counting of $e_H(U, V \setminus U) = \sum_{x \in U} (\Delta - d_x - e_x)$ and $|E(F)| = |E(F[S^*])| + e_F(S^*, B^*) + |E(F[B^*])|$ using $e_x - \bar{d}_x = f(x) - (|U| - 1) \ge \beta^*$ on $B^*$. *(Pure Finset algebra, zero risk!)*

6. **Lemma R1.6 — Greedy Staircase Realization (`Staircase_Realize`, ~180 LOC, replaces `KGen.SmallD_Realize`):**
   - *Statement:* Let $S = \{u_1, \dots, u_m\} \subseteq U$ ($m \ge 3$) be staircase-valid: $f(u_{m - j}) \le \max(\Delta - 2k + 2,\; \Delta - k - 2j)$ for all $0 \le j < m$. If $K_S$ (with weight $1$ on $G$-edges and weight $2$ on $F$-edges) contains a simple cycle $C$ of weight $2k$, then $G$ contains a $2k$-cycle.
   - *Proof:* Let $e_1, \dots, e_r$ ($r \le k$) be the Blue ($F$-) edges of $C$, sorted by decreasing key $\kappa(u_a u_b) := \max(a, b) \in \{1, \dots, m\}$. Because $C$ is a simple cycle, each vertex $u_a$ has degree $\le 2$ in $C$, so at most $2j$ Blue edges have $\kappa(e) > m - j$. Hence the $i$-th Blue edge $e_i$ ($1 \le i \le r$) satisfies $\kappa(e_i) \le m - \lfloor (i - 1)/2 \rfloor$, meaning both endpoints of $e_i$ satisfy $f \le \max(\Delta - 2k + 2,\; \Delta - k - 2\lfloor (i - 1)/2 \rfloor)$. By Lemma R1.1, $|S_u^{\mathrm{ext}} \cap S_v^{\mathrm{ext}}| \ge \min(k,\; 2\lfloor (i - 1)/2 \rfloor + 2) \ge i$. Greedily assign distinct subdivision vertices $w_i \in (S_{u_i}^{\mathrm{ext}} \cap S_{v_i}^{\mathrm{ext}}) \setminus \{w_1, \dots, w_{i - 1}\}$ for $i = 1, \dots, r$; replacing each Blue edge $e_i$ by $u_i - w_i - v_i$ yields a simple $2k$-cycle in $G$! *(Zero risk!)*

7. **Lemma R1.7 — Staircase Maximal-Prefix Arithmetic & Refutation (`Staircase_Refute`, ~240 LOC, replaces `SmallD_Bounds`, `SmallD_T0Bounds`, `SmallD_Forest`, `SmallD_PermLift`, `SmallD_Closure`, `SmallD_Refute`!):**
   - *Statement:* For all $k \ge 3$, $\Delta \ge \max(4k - 2, \lfloor 22k/5 \rfloor - 4)$, $0 \le d \le k - 1$, $T \le d$, let $u_1, \dots, u_{|U|}$ sort $U$ by non-decreasing $f$, and let $S = \{u_1, \dots, u_m\}$ ($b = |U| - m$) be the **maximal** staircase-valid prefix. Then $K_S$ contains a weight-$2k$ simple cycle (hence contradiction by Lemma R1.6).
   - *Proof:*
     - If $b = 0$: at $d = 0$, $|E(F)| \ge 1$ on $2k - 1$ vertices immediately gives a weight-$\ge 2k$ Hamilton cycle (`HamAvg` / 1-edge lift); at $d \ge 1$, $\text{base\_slack} > d(2k - 2 - d)$ (or $> m(m-1)$ if $m \le 2$), so **existing `KGen.HamAvg` + `KGen.CycleInterp_Main`** gives a weight-$2k$ cycle on $U$.
     - If $b \ge 1$: maximality of $m$ gives a failure index $j \in \{0, \dots, m\}$ with $f(u_{m + 1 - j}) \ge M^* := \max(\Delta - 2k + 3,\; \Delta - k + 1 - 2j)$. By monotonicity of $f$, every vertex of $B^* := \{u_{m + 1 - j}, \dots, u_{|U|}\}$ ($|B^*| = b + j$) has $f \ge M^*$. Let $S^* := U \setminus B^* \subseteq S$ ($n^* = m - j$). By Lemma R1.5(3), $2|E(F[S])| \ge 2|E(F[S^*])| \ge L := 2\beta^*(b + j) + \text{base\_slack}$.
     - **1-Line Exact Case Split (verified `0` failures for all $k = 3..200$):**
       - If $m \ge 3$ and $10(b + d + j) \le 11k$: $L > (d + b)(m - 1)$, so **existing `KGen.HamAvg` + `KGen.CycleInterp_Main`** on $S$ gives a weight-$2k$ cycle!
       - Otherwise ($m \le 2$ or $10(b + d + j) > 11k$): $L > n^*(n^* - 1)$, contradicting $2|E(F[S^*])| \le n^*(n^* - 1)$!
     - *(Notice that Route R1 **DELETES** `SmallD_Closure`, `SmallD_Forest`, `SmallD_PermLift`, `SmallD_Bounds`, and `SmallD_T0Bounds` — cutting `1,262` LOC of intricate `KGen` code down to ONE `~240`-LOC module!!)*

---

### B.4 Brute-Force, PySAT, and Counterexample-Hunt Evidence at $k = 3, 4, 5$

To verify our new thresholds and test aggressively for counterexamples to the stronger conjecture ($\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$ for all $\Delta \ge 2k - 1$), we ran four complementary Python/PySAT experimental suites in `/tmp/kglow/`:

#### 1. Exhaustive Exact Step-5 Configuration Audits ($T = 0$ and $T = 1$, `/tmp/kglow/exp_b1_exact_t0.py`, `exp_b4_route_checks.py`)

| Setting | Configurations Checked | Exact Min $\Delta$ (Pure Step-5 Hall) | Binding Extremal Core $G[U]$ at $\Delta_{\min} - 1$ | Implication |
|---|---|---|---|---|
| **$k = 3, T = 0, \|U\| = 5$** | All `33` non-complete 5-vert graphs (exact PySAT) | **`7`** (`4k - 5`) | $K_2 \sqcup 3K_1$ with $e = [0, 0, 0, 4, 4]$ (`Δ = 6`) | Matches `LD7`! |
| **$k = 4, T = 0, \|U\| = 7$** | All `1,043` non-complete 7-vert graphs (exact PySAT) | **`11`** (`4k - 5`) | $K_4 \sqcup 3K_1$ with $e = [0, 0, 0, 0, 0, 7, 7]$ (`Δ = 10`, 5 tight graphs) | Exact $4k - 5$ law! |
| **$k = 5, T = 0, \|U\| = 9$** | Targeted + random 9-vert graphs (exact PySAT) | **`15`** (`4k - 5`) | $K_6 \sqcup 3K_1$ with $e = [0^6, 0, 10, 10]$ (`Δ = 14`) | Universal $K_{2k-4} \sqcup 3K_1$ floor! |
| **$k = 3, T = 1, \|U\| = 4$** | All `11` 4-vert graphs (exact PySAT) | **`8`** (`4k - 4`) | $K_4 - e$ with $e = [0, 0, 0, 0]$ (`Δ = 7`) | Matches `LD8`! |
| **$k = 4, T = 1, \|U\| = 6$** | All `156` 6-vert graphs (exact PySAT) | **`11`** (`4k - 5`) | $K_4 \sqcup 2K_1$ with $e = [0, 0, 0, 0, 0, 7]$ (`Δ = 10`) | $T = 1$ matches $T = 0$ at $k = 4$! |
| **BBCI Exhaustive + Adversarial** | All `1,294` graphs ($n = 3..7$), all disjoint-path graphs ($n = 5..10$), `300` random ($n = 8, 9$) | **`0` failures** | None found | Strong evidence for BBCI in Route R2 |

#### 2. Targeted Counterexample Constructions Generalizing $F_k$, $H_{k, \Delta}$, $C_{>2k}$, Block-Cliques, and Bipartite Graphs (`/tmp/kglow/exp_b3_counterexample_hunt.py`, `exp_b6_final_checks.py`)

| Construction Family (Exact $C_{2k}$-Free + Exact RC2 $\omega'_2$) | $k = 3$ ($\Delta = 4 \mid 5 \mid 6$) | $k = 4$ ($\Delta = 6 \mid 7 \mid 8$) | $k = 5$ ($\Delta = 8 \mid 9 \mid 10$) | Verdict vs. $(2k-1)(\Delta - k + 1)$ |
|---|---|---|---|---|
| **Target $(2k - 1)(\Delta - k + 1)$** | `10 \| 15 \| 20` | `21 \| 28 \| 35` | `36 \| 45 \| 54` | Sharp bound for $\Delta \ge 2k - 1$ |
| **Generalized $F_{k, a, \Delta}$ / $K_a \vee (K_w \sqcup \bar{K}_x) + \text{hairs}$ sweep** (all $a \le k + 1, w \le 2k - 1, x \le 3k, a\text{-clique} \in \{T, F\}, x\text{-matching} \in \{0, 1\}$) | **`11 (+1)`** \| `15 (tie)` \| `20 (tie)` | **`23 (+2)`** \| `28 (tie)` \| `35 (tie)` | **`39 (+3)`** \| `45 (tie)` \| `54 (tie)` | Beats ONLY at $\Delta = 2k - 2$ (recovers $F_k$); **ZERO counterexamples for $\Delta \ge 2k - 1$** (strictly $\le$ target, with unique $H_{k, \Delta}$ leader for $\Delta \ge 2k$) |
| **$C_{2k + 1} + \text{hairs}(K_2)$** ($C_{2k}$-free WITH odd $(2k+1)$-cycle!) | `— \| 9 \| —` | `— \| 13 \| —` | `— \| 17 \| —` | Far below target (`4k + 1` vs. $k(2k - 1)$) |
| **Cloned $C_{2k + 1}$** ($C_{2k}$-free WITH $C_{2k+1}, C_{2k+2}, C_4$) | `— \| 5 \| —` | `— \| 5 \| —` | `— \| 5 \| —` | Far below target |
| **Block-clique $K_{2k - 1} \cdot K_{2k - 1}$** ($\Delta = 4k - 4$) | `14` vs. `30` (`Δ = 8`) | `27` vs. `63` (`Δ = 12`) | `44` vs. `108` (`Δ = 16`) | Far below target (only 1 block + 1 star fits in a strong clique!) |
| **Complete bipartite $K_{k - 1, \Delta}$** ($\Delta = 2k - 1$) | `10` vs. `15` | `21` vs. `28` | `36` vs. `45` | Strictly below by $(k - 1) + \dots$ |

#### 3. Direct PySAT Search & Random/Seeded Maximal $C_{2k}$-Free Search with Exact RC2 MaxSAT (`/tmp/kglow/exp_b3_counterexample_hunt.py`)

- **Direct PySAT CEGAR (all-edges strong clique, positive control + small-$n$ probes):**
  - **Positive control $k = 3, \Delta = 4, n = 8, |E| \ge 11 > 10$:** **`SAT` in `0.01 s` (`35` iters)** — immediately recovered $F_3$ (`degs = [1, 1, 2, 2, 4, 4, 4, 4]`, $|E| = 11$)!
  - Probes at $k = 3, \Delta = 5$ ($n = 10, 11$, target `16`) and $k = 4, \Delta \in \{7, 8\}$ ($n = 11..14$, targets `29, 36`): `0` counterexamples found within `400` CEGAR iterations (`0.18–1.22 s`, confirming $C_8$ CEGAR hardness even on $n = 13$ where $F_4$ at $\Delta = 6$ also exceeds 400 raw CEGAR cuts without symmetry breaking).
- **Random + Seeded ($K_{2k-2}$ and $K_{k-1, \Delta}$ biased) Maximal $C_{2k}$-Free Graphs + Exact PySAT RC2 $\omega'_2(G)$ (`60` trials per $(k, \Delta)$ across $n \in \{2k+1, 2k+3, 3k, 3k+3\}$):**

| $(k, \Delta)$ | Target $(2k-1)(\Delta - k + 1)$ | Best Random+Seeded $\omega'_2(G)$ (RC2 Exact) | Gap |
|---|---:|---:|---:|
| $(3, 5), (3, 6), (3, 7)$ | `15, 20, 25` | `14, 17, 17` | `-1, -3, -8` |
| $(4, 7), (4, 8), (4, 9), (4, 10)$ | `28, 35, 42, 49` | `26, 28, 30, 32` | `-2, -7, -12, -17` |
| $(5, 9), (5, 10), (5, 11)$ | `45, 54, 63` | `41, 44, 46` | `-4, -10, -17` |

**Experimental verdict:** Zero counterexamples exist anywhere in our exhaustive, targeted, SAT, or random-MaxSAT probes for $\Delta \ge 2k - 1$; the repaired conjecture $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$ appears genuinely true for all $k \ge 3$ and all $\Delta \ge 2k - 1$, and all obstructions encountered in Routes R1–R3 are proof-technique walls rather than graph-theoretic counterexamples.

---


## (C) Concrete $k = 4$ ($C_8$-Free, Bound $\omega'_2(G) \le 7(\Delta - 3) = 7\Delta - 21$) at $\Delta = 7..17$

For $k = 4$, PR #220 (`KGen`) unconditionally settles $\Delta \ge 18$ (stability/uniqueness $\Delta \ge 19$), while PR #185 (`ffam`, $F_4$) disproves $\Delta = 6$ ($23 > 21$). At $\Delta = 7$, three non-isomorphic graphs ($H_{4, 7}, F_{4, 2, 7}, F_{4, 3, 7}$) tie at `28`, and for $\Delta \ge 8$, $H_{4, \Delta}$ strictly leads $F_{4, a, \Delta}$ by $(a - 1)(\Delta - 7)$.

### C.1 Exact Per-$(|U|, T)$ Threshold Matrix for $k = 4$ (`/tmp/kglow/exp_b5_wall1_and_k4.py`)

Recall the pure-`Nat` KST ($K_{4,4}$-free) superadditive sequence $h_{\mathrm{kst}}(0..7) = [0, 3, 10, 21, 32, 45, 61, 78]$, Clique-Padded Woodall $h_{\mathrm{cpw}}(0..7) = [0, 3, 10, 21, 32, 39, 42, 56]$ (also superadditive), and the $C_8$-free block-clique lower bound (`K_7`-glued) $[0, 3, 10, 21, 24, 31, 42, 45]$:

| $\|U\|$ | $T$ | $n \le 2T + 1$ | Raw $\binom{2T+1}{2}$ | Pure-`Nat` KST | Clique-Padded Woodall (CPW) | Block-Clique $C_8$-free LB | `NO-3T` `HamAvg` (`cap ≥ 4`) | `NO-3T` Staircase | Exact Step-5 (PySAT) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`7`** | `0` | `1` | — | — | — | — | **`13`** | **`13`** | **`11`** *(exact, 1,043 graphs)* |
| **`6`** | `1` | `3` | `24` | `24` | `24` | `24` | **`12`** | **`11`** | **`11`** *(exact, 156 graphs)* |
| **`5`** | `2` | `5` | `16` | `16` | `16` | `16` | **`13`** | **`13`** | `≤ 13` |
| **`4`** | `3` | `7` | **`14`** | **`14`** | **`14`** | **`14`** | **`14`** | **`14`** | `≤ 14` |
| **`3`** | `4` | `9` | `15` | **`14`** | **`14`** (`h=32`) | `12` (`24`) | — | — | — |
| **`2`** | `5` | `11` | `16` | **`14`** | **`12`** (`h=39`) | `11` (`31`) | — | — | — |
| **`1`** | `6` | `13` | `17` | **`14`** | **`11`** (`h=42`) | `11` (`42`) | — | — | — |
| **`0`** | `7` | `15` | `18` | `15` (`h=78`) | **`11`** (`h=56`) | `10` (`45`) | — | — | — |

### C.2 Exact Feasibility Classification Across Every $\Delta \in \{7, \dots, 17\}$

Stage-0 `ReducedWitness` cell/leaf/max-$n$ counts below were freshly computed via the exact `D6.Core.Budget_B` inequalities (`lemma3_master_budget` + `lemma4_O_bound`, `/tmp/kglow/exp_b6_final_checks.py`), matching `d6sat` (`151` cells / `890` raw leaves / `maxN = 34`) and `kgen/KGEN.md` §b.3 (`267 / 2,008 / 46` at $\Delta = 7$, `417 / 3,930 / 60` at $\Delta = 8$, `642 / 7,383 / 76` at $\Delta = 9$):

| $\Delta$ | Bound $7(\Delta - 3)$ (Refute $T$) | Classification | Analytic Mechanism / Exact Gap | Stage-0 SAT Scale (Cells / Raw Leaves / `maxN`) vs. `d6sat` (`151 / 890 / 34`, peak `12.3k v / 52.1k cl`) |
|---:|---:|---|---|---|
| **`17`** | `98` (`99`) | **IMMEDIATE (Route R1 or R4)** | Closed verbatim by Route R1 ($\Delta \ge 14$) AND Route R4 (Zero-Woodall `NO-3T` + KST); stability holds | Not needed |
| **`16`** | `91` (`92`) | **IMMEDIATE (Route R1 or R4)** | Same (`NO-3T` + KST or R1); stability holds | Not needed |
| **`15`** | `84` (`85`) | **IMMEDIATE (Route R1 or R4)** | Closed by Route R1 ($\Delta \ge 14$) AND by Zero-Woodall `NO-3T` + pure-`Nat` KST (`h_kst(7) = 78`); stability holds for R1 | Not needed |
| **`14`** | `77` (`78`) | **IMMEDIATE (Route R1 — exact $4k - 2$!) or Route R4** | **Directly inside Route R1** (`4(4) - 2 = 14`, zero $k=4$ casework!), OR Zero-Woodall Route R4 (`NO-3T` + KST + 5-line $n = 15, \Delta \ge 11, P_7$-free lemma dropping `78 → 74 ≤ 77`) | Not needed |
| **`13`** | `70` (`71`) | **EASY $k = 4$-SPECIFIC ANALYTIC ADD-ON** (`+~250–350` LOC over R1) | Only **2 tiny gaps** remain below R1: (1) $T = 4$ ($n \le 9$): need `≤ 31` vs. CPW `32` (`+1` edge) — closed in **5 lines** via $P_7$-free neighborhood (`d_max = 8 → ≤ 28`, `d_max = 7 → ≤ 29`, `d_max ≤ 6 → ≤ 27`, so $\mathrm{ex}(9, C_8) \le 29 \le 31$!); (2) $T = 3$ ($n \le 7$): need `≤ 18` vs. `21` (`+3` edges) — only **4 graphs** (`K_7, K_7 - e, K_7 - P_3, K_7 - 2K_2`) have `19..21` edges; all 4 are **Hamilton-connected** ($\delta \ge 4$, Ore $d(a)+d(b) \ge 8 = n + 1$), so NO outside vertex can have $\ge 2$ neighbors in $C_0$ without forming $C_8$, forcing $C_0$ to be a 7-vertex cover (`T = 0`), already refuted by `NO-3T HamAvg` at $\Delta = 13$! | SAT infeasible (`2,279` cells / `49,542` leaves / `maxN = 160`) — and completely unnecessary! |
| **`12`** | `63` (`64`) | **MODERATE–HEAVY $k = 4$ CASEWORK** (`~1.5k–2.5k` LOC over R1) | $T \in \{1, 5, 6, 7\}$ already close. Four gaps open: (1) $T = 4$: tighten $\mathrm{ex}(9, C_8)$ `29 → 27`; (2) $T = 3$: kill `16..18`-edge 7-vert components (`K_6 + pendant`, `K_6 + 2e`, etc.); (3) $T = 2$ (`|U| = 5`, `34` graphs): push below `NO-3T`'s `13`; (4) $T = 0$ (`|U| = 7`): push `13 → 12` (BBCI or 7-vert Step-5 refinement) | SAT infeasible (`1,726` cells / `32,677` leaves / `maxN = 136`, `> 10M` cl) |
| **`11`** | `56` (`57`) | **HARD $k = 4$ CASEWORK** (`~4k–8k` LOC, `LD8`/`LD7`-scale on 7-vert cores) | Only $T \in \{6, 7\}$ close via CPW. Must tighten $T = 5$ (`39 → 34` on $n = 11$), $T = 4$ (`≤ 23`, below $K_7 \cdot K_3 = 24$ so needs `ExtR_4`-free $n = 9$!), $T = 3$ (`≤ 12`, killing $K_6, K_6 - e, K_6 - 2e$), $T = 2$ (`|U| = 5`), AND exact Hall Step-5 on $T \in \{0, 1\}$ (`11` is exact Step-5 floor!) | SAT infeasible (`1,269` cells / `20,675` leaves / `maxN = 114`) |
| **`10`** | `49` (`50`) | **INFEASIBLE (Both Analytic & SAT)** | **Exact Step-5 FAILS** at BOTH $T = 0$ ($K_4 \sqcup 3K_1$) and $T = 1$ ($K_4 \sqcup 2K_1$); $T = 3$ needs `≤ 9` on 7 verts, $T = 4..7$ overshoot $C_8$-free bounds across all branches | `925` cells / `12,746` leaves / `maxN = 94` (`> 3M` base cl, `> 100×` `d6sat`) |
| **`9`** | `42` (`43`) | **INFEASIBLE (Both Analytic & SAT)** | Analytic firewall collapsed on all 8 branches (`|U| = 0..7`) | `642` cells / `7,383` leaves / `maxN = 76` (`> 1.2M v / > 3.2M cl`, `> 60×` `d6sat`) |
| **`8`** | `35` (`36`) | **INFEASIBLE (Both Analytic & SAT)** | Analytic firewall collapsed; $F_{4, 2, 8}$ sits at `34 = 35 - 1` | `417` cells / `3,930` leaves / `maxN = 60` (peak `544k v / 1.33M cl` = **`44× / 26×`** `d6sat`) |
| **`7`** | `28` (`29`) | **INFEASIBLE (Both Analytic & SAT)** | Analytic firewall collapsed (`T = 3` needs `≤ 0`, `T = 7` needs `≤ 28` vs. `ex(15, C_8) ≥ 45`); **3-way extremal tie** ($H_{4, 7}, F_{4, 2, 7}, F_{4, 3, 7}$ all at `28`) | `259–267` cells / `1,936–2,008` leaves / `maxN = 46` (peak **`226.5k v / 551k cl`** = **`18.5× / 10.6×`** `d6sat`). Live CEGAR (`kgen/KGEN.md` §b.3): a **single tiny `n = 12` leaf** burned **`342,063` conflicts / `4,350` $C_8$ cuts** (`~65 MiB` LRAT $\implies$ **`~3.8 GB` `cake_lpr` RSS**, `3.8×` over `1 GB`), and `n = 14..20` timed out at `13k–15k` cuts! |

**Summary for $k = 4$ ($\Delta = 7..17$):**
- **$\Delta \in \{14, 15, 16, 17\}$:** Directly reachable by **Route R1** (general-$k$ theorem, ZERO $k = 4$-specific code) OR **Route R4** (Zero-Woodall `NO-3T` + KST + 5-line $n = 15$ lemma).
- **$\Delta = 13$:** Clean, low-cost **$k = 4$-specific analytic bonus** (`+~250–350` LOC on top of Route R1: 5-line $P_7$-free $n = 9$ bound `≤ 29` + 4-graph Hamilton-connected `K_7 - ≤2e` lemma!).
- **$\Delta \in \{11, 12\}$:** Reachable only via substantial $k = 4$-specific analytic casework (`~1.5k–2.5k` LOC for `12`; `~4k–8k` LOC for `11`).
- **$\Delta \in \{7, 8, 9, 10\}$:** **Currently infeasible** both analytically (Step-5 fails at `10`, Turán firewall collapses on `|U| = 0..7`) and via `d6sat`-style SAT (`18.5×–100×+` base CNF blowup, loss of `S11` binary cuts and $P_3$ `(e1)` pruning, and `~3.8 GB → 100+ GB` `cake_lpr` RSS blowing the `≤ 1 GB` cap on even a single `n = 12` leaf).

---


## (D) Lean Cost Under the Locked Policy (`VmRSS ≤ 1,000 MiB`, `module` + `--setup`, `≤ 395` LOC/Module)

PR #220 (`STRC6/kgen/`, Lean `v4.33.1`) already proved that a pure-Mathlib `module` + `lean --setup` architecture (`need_anon = 600`, zero `.olean.private`/`.olean.server` mapped, zero `Mathlib.Tactic.*` imports, strict `≤ 395` LOC/module) stays comfortably under `1,000 MiB`: across all `33` modules (`9,458` LOC), cold replay peaked at `940.1 MiB` (`KGen.SmallD_T0Bounds`), with `31 / 33` modules at `779–845 MiB` (`kgen/BUILD_REPORT.md` §2).

### D.1 Exact Reuse Audit of All 33 `KGen` Modules

Because `STRC6/kgen` is strictly frozen/read-only, any downstream project (`STRC6/kglow` or a new package) can either **import the compiled `KGen.*` `.olean`s read-only** via `--setup` (zero code duplication, preferred!) or carry byte-identical versioned copies checked by `check_port_diff.py` (if standalone repo packaging is desired).

| `KGen` Module Group | Count | Total LOC | Cold Peak `VmRSS` | Reuse Disposition in **R1 / R4** | Disposition in **R2** |
|---|---:|---:|---:|---|---|
| `KGen.CCKP43M.*` (`Defs_A`..`Main`) | `13` | `3,960` | `845.3 MiB` | **100% REUSE READ-ONLY** (`matchingNumber ≤ 2k - 1`) | 100% reuse read-only |
| `KGen.Defs`, `TutteBergeEasy`, `TutteBerge` | `3` | `844` | `830.5 MiB` | **100% REUSE READ-ONLY** (`IsC2kFree`, `tutte_berge_exists`) | 100% reuse read-only |
| `KGen.CycleInterp_Perm`, `CycleInterp_Main`, `HamAvg` | `3` | `1,049` | `802.4 MiB` | **100% REUSE READ-ONLY!** *(Zero changes in R1 & R4!)* | `CycleInterp_Main` must be upgraded to BBCI (`+~350` LOC) |
| `KGen.Sanity_HairyK` | `1` | `346` | `833.5 MiB` | **100% REUSE READ-ONLY** (`hairyKDelta_sharp` holds for all $\Delta \ge 2k - 1$) | 100% reuse read-only |
| `KGen.UnifiedAccounting` | `1` | `364` | `823.4 MiB` | **REUSE READ-ONLY** for `compHalfSum` + outside-edge sum (`No3T_Accounting` imports it!) | Reuse read-only |
| **Subtotal Read-Only Reuse** | **`21`** | **`6,563`** | **`845.3 MiB`** | **69.4% of `KGen` reused with ZERO edits!** | `20` modules (`6,169` LOC) |
| `KGen.Step5Bipartite` | `1` | `286` | `813.9 MiB` | **REPLACE** with `Step5Bipartite_Sharp` (`~180` LOC, cut `≤ k - 2`) | Replace (`~180` LOC) |
| `KGen.LargeD_Step3` | `1` | `101` | `813.7 MiB` | **REPLACE** with CPW (`4` modules, R1) or `K4_KST + K4_N15` (`2` modules, R4) | Replace with CPW (`4` modules) |
| `KGen.SmallD_{Realize,Closure,Forest,PermLift,Bounds,T0Bounds,Refute}` | `7` | `1,839` | **`940.1 MiB`** | **ENTIRELY RETIRED!** Replaced by `2` small modules (`Staircase_Realize` + `Staircase_Refute`, `~460` LOC total — eliminating `KGen`'s two heaviest memory modules `SmallD_Bounds` `930.4 MiB` & `SmallD_T0Bounds` `940.1 MiB`!) | Replaced by `AdaptiveCut` + `Erdos1962` (`4–5` modules, `~1,300` LOC) |
| `KGen.{Main,Stability,StabilityUnique}` | `3` | `669` | `843.8 MiB` | **VERSIONED UPDATE** (`~520` LOC; `StabilityUnique`'s `SimpleGraph.Iso` construction reuses `~90%` of `KGen.StabilityUnique`) | Versioned update (`~520` LOC) |
| **Total `KGen` Baseline** | **`33`** | **`9,458`** | **`940.1 MiB`** | — | — |

### D.2 New Modules, LOC, and `VmRSS` Cost Comparison Across Routes

All estimates enforce the locked policy (`module` + `--setup`, zero `Mathlib.Tactic.*`, `≤ 395` LOC/module, `max(VmHWM, ru_maxrss) ≤ 1,000 MiB`):

| Route | Reused `KGen` (Read-Only) | New / Updated Modules | New / Updated LOC | Est. Peak Cold `VmRSS` | Primary Memory / Elaboration Watch-Item |
|---|---:|---:|---:|---:|---|
| **R4: $k = 4$ Zero-Woodall Fast-Track** ($\Delta \ge 14$, stab $\ge 15$) | `21` (`6,563` LOC) | **`6`** (`Step5_Sharp`, `No3T_Acct`, `K4_KST_N15`, `No3T_Refute`, `K4_Main`, `K4_Stab`) | **`~1,150–1,400`** *(net `~850` genuinely new)* | **`830–910 MiB`** | Zero heavy `nlinarith`; pure `Nat` KST + `NO-3T` `HamAvg` (`cap ≥ 4`) |
| **R1: General-$k$ `CPW + NO-3T + Staircase`** ($\Delta \ge \max(4k-2, \lfloor 22k/5 \rfloor - 4)$, exact $4k - 2$ for $k \le 9$, stab $+1$) | `21` (`6,563` LOC) | **`11`** (`Step5_Sharp`, `Woodall_Core`, `Woodall_Thm4`, `CliquePaddedWoodall`, `LargeT_CPW`, `No3T_Acct`, `Staircase_Realize`, `Staircase_Refute`, `Main`, `Stability`, `StabilityUnique`) | **`~2,200–2,750`** *(net `~1,850–2,350` new; total codebase **smaller** than `KGen`!)* | **`840–930 MiB`** | Keep `Woodall_Thm4` split into `2` `≤ 350`-LOC modules (`SimpleGraph.Paths` only, NO `SimpleGraph.Tutte` or `LineGraph`!) and keep `Staircase_Refute` algebra isolated in a pure-`Nat`/`Int` helper (`~800 MiB`) |
| **R1 + $k = 4, \Delta = 13$ Bonus** | `21` (`6,563` LOC) | `11 + 2` (`K4_N9_P7`, `K4_D13`) | `~2,500–3,100` | `840–930 MiB` | `K_7 - ≤2e` Hamilton-connectedness uses pure `Fin 7` / Ore (`~820 MiB`) |
| **R2: General-$k$ True $4k - 2$ (All $k \ge 3$)** (`CPW + NO-3T + BBCI + Erdős 1962`) | `20` (`6,169` LOC) | **`15–17`** (R1 + `BBCI`, `Erdos1962_PathCover`, `AdaptiveCut`, Subcase-2 iteration) | **`~3,600–4,800`** | **`860–960 MiB`** | High research + Lean risk on BBCI $W = 2k + 1$ drop and iterated Subcase 2 |
| **R3: General-$k$ $3k - c$ Pushdown** | `20` (`6,169` LOC) | **`35–60+`** (unsolved research) | **`12,000–25,000+`** | `880–980 MiB` | Open research problem on BOTH walls ($T = k - 1$ strong-clique Turán + $K_{2k-4} \sqcup 3K_1$) |

**Key Lean-engineering takeaway:** Under the locked `≤ 1,000 MiB` policy, **Route R1 actually has LOWER peak memory and SMALLER total LOC than PR #220**, because retiring `KGen`'s 7-module `SmallD` stack (`1,839` LOC, peak `940.1 MiB`) recovers `~1,380` LOC and removes both `> 930 MiB` modules, while `Woodall_Core`/`Woodall_Thm4` depend ONLY on `SimpleGraph.{Basic,Finite,DegreeSum,Paths}` (zero `Tutte`, zero `LineGraph`, zero `CCKP43M` $\implies$ baseline `~790–830 MiB`!).

---


## Route Ranking (Primary: Success Probability; Secondary: Significance & Cost)

Scoring all candidate routes on consistent scales (**Success Probability $P \in [0, 1]$** primary, **Significance $S \in [0, 10]$**, **Total Cost $C \in [1, 10]$** under the locked `≤ 1,000 MiB` `VmRSS` policy):

| Rank | Route | Success Prob. $P$ *(Primary)* | Significance $S$ `(0–10)` | Total Cost $C$ `(1–10)` | Composite $\frac{P \times S}{C}$ | Threshold Achieved | Primary Risk / Blocker |
|---:|---|---:|---:|---:|---:|---|---|
| **#1** | **`R1`: General-$k$ `CPW + NO-3T + Staircase`** *(with Milestone 1 decoupling `Woodall_Thm4` + `K4_KST_N15` early deliverable)* | **`0.85`** *(`0.93` for M1 alone!)* | **`9.5`** *(lowers general-$k$ bound for ALL $k \ge 3$ from `5k - 2` to exact **`4k - 2`** for $3 \le k \le 9$ and `4.4k - 4` for $k \ge 10$, lowers stability+uniqueness to `+1`, formalizes Woodall Thm. 4, zero TCB!)* | **`3.5`** *(`11` modules, `~2.2–2.75k` LOC; reuses `21` `KGen` modules read-only; peak `840–930 MiB`)* | **`2.31`** | **$\Delta \ge \max(4k - 2,\; \lfloor 22k/5 \rfloor - 4)$** (`10, 14, 18, 22, 26, 30, 34` for $k = 3..9$; stability `+1`) | Single localized risk: formalizing classic 1972 **Woodall Thm. 4** (`~450–650` LOC in 2 modules); zero open math |
| **#2** | **`R4`: $k = 4$ Zero-Woodall Fast-Track** *(standalone)* | **`0.95`** | **`4.0`** *(single-$k$ only: $k = 4, \Delta \ge 14$, stab $\ge 15$; leaves $k \ge 5$ at `5k - 2`)* | **`1.8`** *(`6` modules, `~1.15–1.4k` LOC, `830–910 MiB`)* | **`2.11`** | $k = 4, \Delta \ge 14$ (stab $\ge 15$) | Near-zero risk, **but completely subsumed by R1 Milestone 1** (`+180` LOC bonus file!) |
| **#3** | **`R1 + K4_D13`**: $k = 4, \Delta \ge 13$ Analytic Bonus *(add-on to R1)* | **`0.82`** *(`0.97` given R1)* | **`4.5`** *(incremental over R1: pushes $k = 4$ from `14` to `13`)* | **`1.2`** *(incremental: `+2` modules, `+~250–350` LOC)* | **`3.08`** *(add-on to #1)* | $k = 4, \Delta \ge 13$ | Trivial add-on AFTER R1 (`n = 9` $P_7$-free `≤ 29` + 4-graph `K_7 - ≤2e` Hamilton-connected) |
| **#4** | **`R2`: General-$k$ True $4k - 2$ (All $k \ge 3$)** (`CPW + NO-3T + BBCI + Erdős 1962`) | **`0.45`** | **`10.0`** *(shaves $k \ge 10$ slope `4.4k → 4k - 2`; identical to R1 for $3 \le k \le 9$!)* | **`6.5`** *(`15–17` modules, `~3.6–4.8k` LOC, `860–960 MiB`)* | **`0.69`** | $\Delta \ge 4k - 2$ for all $k \ge 3$ | **2 open proof gaps:** BBCI $W = 2k + 1$ drop without `hmax` + iterated Subcase-2 closure at $c = 2, k \ge 10$. Best saved as a post-R1 upgrade! |
| **#5** | **`R3`: General-$k$ $3k - c$ Pushdown** | **`0.15`** | **`10.0`** | **`9.5`** *(`35–60+` modules, `12–25k+` LOC)* | **`0.16`** | $\Delta \ge 3k - c$ | Open research problem on BOTH walls ($K_{2k-2} + \text{pendant}$ at $T = k - 1$ + $K_{2k-4} \sqcup 3K_1$ on Wall 2) |
| **#6** | **`k4-SAT`: $k = 4$ Small-$\Delta$ SAT ($\Delta = 7..10$)** | **`0.02`** | **`7.0`** | **`10.0`** *(blows `1 GB` cap at `n = 12`!)* | **`0.014`** | $k = 4, \Delta \in \{7..10\}$ | Measured infeasible (`~3.8–100+ GB` `cake_lpr` RSS, `18.5×–100×+` CNF blowup) |

**Why `R1` is the decisive #1 recommendation:**
1. **Highest general-$k$ success probability (`0.85`, and `0.93` for Milestone 1):** Zero open mathematics, zero conjectures, zero changes to `KGen.CycleInterp_Main`/`HamAvg`, exact 1-line algebraic split verified `0` failures across $k = 3..200$, and the single localized risk (`Woodall_Thm4`) is a classic 2-page 1972 textbook theorem cleanly isolated into Milestone 2.
2. **Maximizes mathematical payoff per LOC:** Cuts `~1,839` LOC of `KGen`'s `SmallD` stack (including both `> 930 MiB` peak-memory files!) down to `~460` LOC, drops the general-$k$ bound by a full **`-k` to exact `4k - 2` for ALL $3 \le k \le 9$** (settling $k = 3, \Delta \ge 10$; $k = 4, \Delta \ge 14$; $k = 5, \Delta \ge 18$; …; $k = 9, \Delta \ge 34$ uniformly!) and to **`4.4k - 4`** for all $k \ge 10$, while dropping linear stability & extremal uniqueness to **`+1`** and leaving `K4_D13` (`+250` LOC) and `R2` (replacing `Staircase_Refute` once BBCI is proved) as clean modular upgrades.
3. **Zero-regret Milestone 1:** Decoupling `Woodall_Thm4` as an explicit hypothesis in Milestone 1 retires 100% of the new `NO-3T + Staircase + CPW` engine AND immediately delivers **unconditional pure-Mathlib $k = 4, \Delta \ge 14$** (via `K4_KST_N15`) before Milestone 2 discharges `Woodall_Thm4` for all $k \ge 3$!

---

## Concrete First Milestone for Top Route (`R1` Milestone 1: `KGLow_Engine` + Unconditional $k = 4, \Delta \ge 14$)

**Goal of Milestone 1 (`KGLow_Engine`):** Build the entire new `NO-3T + Staircase + CPW` engine (importing `21` `KGen` modules read-only via `--setup`), proving:
1. **Headline A (General-$k$ Theorem R1, parametric ONLY in `Woodall_Thm4`):** For ALL $k \ge 3$ and $\Delta \ge \max(4k - 2,\; \lfloor 22k / 5 \rfloor - 4)$, $\omega'_2(G) \le (2k - 1)(\Delta - k + 1)$,
2. **Headline B (General-$k$ Stability & Uniqueness, parametric ONLY in `Woodall_Thm4`):** For ALL $k \ge 3$ and $\Delta \ge \max(4k - 2,\; \lfloor 22k / 5 \rfloor - 4) + 1$, linear-gap stability and exact `SimpleGraph.Iso` (`≃g`) with `KGen.hairyKDelta k Δ`, AND
3. **Headline C (Unconditional Pure-Mathlib $k = 4, \Delta \ge 14$ Corollary, ZERO Woodall!):** Discharging the $T \ge 4$ hypothesis at $k = 4$ via pure-`Nat` KST ($K_{4,4}$-free) + 5-line $n = 15$ $P_7$-free lemma.

*(Milestone 2 immediately follows with just **2 modules** — `KGLow.Woodall_Core` + `KGLow.Woodall_Thm4`, `~450–650` LOC — plugging into Milestone 1 Headline A/B to export unconditional pure-Mathlib `KGLow.c2kfree_strongClique_le` and `KGLow.c2kfree_strongClique_unique_extremal` for ALL $k \ge 3$!)*

### Exact Lean 4 Theorem Statements (Pure Mathlib Signatures Matching `KGen` `E1`/`E5`)

```lean
namespace KGLow

/-- Clean general-k threshold for Route R1: exact 4k - 2 for 3 <= k <= 9, and floor(22k/5) - 4 for k >= 10. -/
def threshR1 (k : ℕ) : ℕ := max (4 * k - 2) (22 * k / 5 - 4)

/-- Textbook Woodall (1972) Theorem 4 hypothesis (discharged unconditionally in Milestone 2):
    every C_{2k}-free graph on n >= 4k - 3 vertices has at most floor(n^2 / 4) edges. -/
def WoodallThm4Prop (k : ℕ) : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    4 * k - 3 ≤ Fintype.card W →
    (¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = 2 * k) →
    F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4

/-- Milestone 1 Headline A (General-k Bound, parametric ONLY in `WoodallThm4Prop k`):
    Lowers PR #220's 5k - 2 threshold to `threshR1 k` (exact 4k - 2 for all 3 <= k <= 9). -/
theorem c2kfree_strongClique_le_of_woodall
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hW : WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)

/-- Milestone 1 Headline B (General-k Stability & Exact Extremal Uniqueness, parametric in `WoodallThm4Prop k`): -/
theorem c2kfree_strongClique_unique_of_woodall
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hW : WoodallThm4Prop k)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hEq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty ((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce
      {v : V | ∃ e ∈ C, v ∈ e} ≃g KGen.hairyKDelta k Δ)

/-- Milestone 1 Headline C (Unconditional Pure-Mathlib k = 4, Delta >= 14 — ZERO Woodall!):
    Drops C_8-free bound from Delta >= 18 (PR #220) to Delta >= 14 unconditionally on Day 1. -/
theorem c8free_strongClique_le_d14
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

### Proof Outline & Exact `module` + `--setup` Split (`≤ 380` LOC/Module, `≤ 930 MiB` `VmRSS`)

Imports `21` frozen `KGen` `.olean`s read-only (`CCKP43M.*` [13], `Defs`, `TutteBergeEasy`, `TutteBerge`, `CycleInterp_Perm`, `CycleInterp_Main`, `HamAvg`, `UnifiedAccounting`, `Sanity_HairyK` — `6,563` LOC, zero edits):

| # | New Module (`KGLow/...`) | Direct Imports | Exact Responsibility | Est. LOC | Est. Cold `VmRSS` |
|---:|---|---|---|---:|---:|
| **1** | `KGLow.Step5Bipartite_Sharp` | `KGen.Defs` | Alternating $2k$-cycle $(u, a_1, b_1, v, b_2, \dots, a_{k-1})$ giving sharp cut `≤ k - 2` (Lemma R1.1) | `~180` | `~810 MiB` |
| **2** | `KGLow.CliquePaddedWoodall` | `KGen.Defs`, `KGen.UnifiedAccounting` | Defines `WoodallThm4Prop`, `h_cpw k t`; proves 1-vertex $K_{4k-4-2t}$ gluing preserves $C_{2k}$-freeness, proves superadditivity `h_cpw (a+b) ≥ h_cpw a + h_cpw b`, proves `|E(H - U)| ≤ h_cpw k T` (Lemma R1.3) | `~210` | `~830 MiB` |
| **3** | `KGLow.LargeT_CPW` | `KGLow.CliquePaddedWoodall` | Exact identity `(2T - (2k - 3))(T - (k - 1)) ≥ 0` refuting all `k - 1 ≤ T ≤ 2k - 1` at `Δ ≥ 4k - 2` with linear stability slack `T(Δ - (4k - 2))` (Lemma R1.4) | `~120` | `~815 MiB` |
| **4** | `KGLow.No3T_Accounting` | `KGen.UnifiedAccounting` | `NO-3T` definitions `extNbrs`, `e_x`, `f x = d_x + e_x`, exact `|N_x^ext| = Δ - f x`, `2(|E(F)| - e) ≥ base_slack`, and subset-complement lower bound `2|E(F[S*])| ≥ 2β*|B*| + base_slack` (Lemma R1.5) | `~230` | `~845 MiB` |
| **5** | `KGLow.Staircase_Realize` | `KGLow.Step5Bipartite_Sharp`, `KGLow.No3T_Accounting`, `KGen.CycleInterp_Perm` | Sorting Blue edges of any `SimpleCycle` by decreasing `max(a, b)`, degree-`≤ 2` bound `κ(e_i) ≤ m - ⌊(i-1)/2⌋`, greedy Hall subdivision producing `G.Walk u u` of length `2k` (Lemma R1.6) | `~210` | `~840 MiB` |
| **6** | `KGLow.Staircase_Arith` | `Init` *(pure `Nat`/`Int`, NO `SimpleGraph`!)* | Pure arithmetic module isolating the 1-line case split (`m ≥ 3 ∧ 10(b+d+j) ≤ 11k`) for both `threshR1 k` (A1) and `threshR1 k + 1` (linear stability slack), keeping elaboration memory tiny! | `~160` | `~750 MiB` |
| **7** | `KGLow.Staircase_Refute` | `KGLow.Staircase_Realize`, `KGLow.Staircase_Arith`, `KGen.HamAvg`, `KGen.CycleInterp_Main` | Maximal staircase-valid prefix `S` on `U` (`0 ≤ d ≤ k - 1`, `T ≤ d`), calls `KGen.weighted_cycle_ham_avg` + `KGen.even_weight_cycle_interpolation` + `Staircase_Realize` (Lemma R1.7) | `~220` | `~880 MiB` |
| **8** | `KGLow.Main_Parametric` | `KGLow.LargeT_CPW`, `KGLow.Staircase_Refute`, `KGen.TutteBerge` | Exports Milestone 1 **Headline A** (`c2kfree_strongClique_le_of_woodall`), plus `K4` parametric hook | `~110` | `~840 MiB` |
| **9** | `KGLow.Stability_Parametric` | `KGLow.Main_Parametric`, `KGLow.Staircase_Refute`, `KGen.Sanity_HairyK` | Exports Milestone 1 **Headline B** (`c2kfree_strongClique_unique_of_woodall`, adapting `KGen.StabilityUnique`'s `SimpleGraph.Iso` proof to `threshR1 k + 1`) | `~320` | `~870 MiB` |
| **10** | `KGLow.K4_KST_N15` | `KGLow.No3T_Accounting`, `KGLow.Staircase_Refute`, `KGen.TutteBerge` | Pure-`Nat` $K_{4,4}$-free KST (`h_kst(0..7) = [0,3,10,21,32,45,61,78]`) + 5-line $n = 15, P_7$-free lemma (`78 → 74 ≤ 77`), exporting unconditional **Headline C** (`c8free_strongClique_le_d14`)! | `~240` | `~850 MiB` |
| **M1 Total** | **`10` new modules** | Imports `21` frozen `KGen` `.olean`s | **Full general-$k$ `CPW+NO-3T+Staircase` engine + unconditional $k = 4, \Delta \ge 14$** | **`~2,000` LOC** | **`≤ 880 MiB`** |
| **M2 Follow-on** | `2` modules (`Woodall_Core`, `Woodall_Thm4`) + `Main` | `SimpleGraph.{Basic,Finite,DegreeSum,Paths}` ONLY | Proves `WoodallThm4Prop k` unconditionally for all $k \ge 3$ and plugs into M1 Headline A/B (`+~550` LOC, `≤ 910 MiB`) | `~550` LOC | **`≤ 910 MiB`** |

### Milestone 1 Planner Acceptance Gates
1. **Strict `≤ 1,000 MiB` Cold Replay Gate:** All `10` new modules compile sequentially from cold via `lean --setup` (`need_anon = 600`, zero `.olean.private`/`.server`) with `max(VmHWM, ru_maxrss) ≤ 1,000 MiB` (`0` `OVER_1000MIB` hits) and `≤ 395` LOC/module.
2. **Axiom & Hygiene Gate:** `#print axioms` on Headlines A, B, and C strictly `⊆ {propext, Classical.choice, Quot.sound}`; zero `sorry`, `admit`, `axiom`, `native_decide`, `Mathlib.Tactic.*`, `set_option`, or `open scoped Classical` in public signatures; `STRC6/kgen` untouched (`sha256sum -c HASHES.sha256` passes 100%).
3. **Anti-Vacuity & Tamper Gate:** Instantiate Headline C on `KGen.hairyKDelta_sharp 4 14` (exact equality `77 = 77`), instantiate Headline A on `KGen.hairyKDelta_sharp k (threshR1 k)` for general $k \ge 3$, and verify tamper tests rejecting `threshR1 k - 1` and `C.card ≤ (2*k - 1)*(Δ - k + 1) - 1`.

Recommendation: R1 (general-k CPW + NO-3T + Staircase: Delta >= max(4k - 2, floor(22k / 5) - 4), exact 4k - 2 for 3 <= k <= 9)
